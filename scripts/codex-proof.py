#!/usr/bin/env python3
"""Launch Codex with this project's MCP settings, including MCP management subcommands."""
import json
import os
from pathlib import Path
import sys
import tomllib

root = Path(__file__).resolve().parents[1]
config = tomllib.loads((root / ".codex/config.toml").read_text())
argv = ["codex", "--cd", str(root)]
for key, value in config["mcp_servers"]["lean-lsp"].items():
    argv += ["--config", "mcp_servers.lean-lsp." + key + "=" + json.dumps(value, ensure_ascii=False)]
os.execvp(argv[0], argv + sys.argv[1:])
