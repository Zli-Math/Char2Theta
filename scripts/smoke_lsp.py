#!/usr/bin/env python3
"""Exercise the actual stdio MCP server and Lean diagnostics in this project."""
import asyncio
import json
from pathlib import Path

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client


def structured(result):
    data = result.structured_content
    if data is None:
        data = json.loads(next(c.text for c in result.content if c.type == "text"))
    return data.get("result", data)


async def main():
    root = Path(__file__).resolve().parent.parent
    scratch = root / ".harness/LspSmoke.lean"
    scratch.parent.mkdir(exist_ok=True)
    scratch.write_text("import Char2Theta\nexample : (1 : Nat) + 1 = 2 := by\n  rfl\n")
    params = StdioServerParameters(command="bash", args=[str(root / "scripts/lean-lsp.sh")], cwd=str(root))
    async with asyncio.timeout(240):
        async with stdio_client(params) as (read, write):
            async with ClientSession(read, write) as session:
                await session.initialize()
                tools = {t.name: t for t in (await session.list_tools()).tools}
                required = {"lean_goal", "lean_diagnostic_messages"}
                assert required <= tools.keys(), "Required Lean tools missing"
                relative = str(scratch.relative_to(root))
                diagnostic = await session.call_tool("lean_diagnostic_messages", {"file_path": relative})
                assert not diagnostic.is_error, diagnostic
                valid = structured(diagnostic)
                assert valid["success"] and not valid["partial"] and not valid["timed_out"], valid
                assert not any(i["severity"] == "error" for i in valid["items"]), valid
                print("PASS MCP valid diagnostics", flush=True)
                goal = await session.call_tool("lean_goal", {"file_path": relative, "line": 3})
                assert not goal.is_error, goal
                goal_text = json.dumps(goal.model_dump(mode="json"), ensure_ascii=False)
                assert "⊢" in goal_text and "1" in goal_text, goal_text
                print("PASS MCP goal state", flush=True)
                scratch.write_text("import Char2Theta\nexample : (1 : Nat) = 2 := by\n  rfl\n")
                bad = await session.call_tool("lean_diagnostic_messages", {"file_path": relative})
                invalid = structured(bad)
                assert not invalid["success"] and not invalid["partial"] and not invalid["timed_out"], invalid
                assert any(i["severity"] == "error" and "rfl" in i["message"] for i in invalid["items"]), invalid
                result = {"status": "passed", "tools": len(tools),
                          "checked": ["initialize", "list_tools", "valid_diagnostics", "goal_state", "invalid_proof_diagnostics"],
                          "goal": goal.model_dump(mode="json"), "valid_diagnostics": valid,
                          "invalid_diagnostics": bad.model_dump(mode="json")}
                (root / ".harness/lsp-smoke.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
                print(json.dumps({"status": "passed", "tools": len(tools), "checked": result["checked"]}))
    scratch.unlink(missing_ok=True)


if __name__ == "__main__":
    asyncio.run(main())
