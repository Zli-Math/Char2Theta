#!/usr/bin/env bash
set -euo pipefail
project_dir="$(cd "$(dirname "$0")/.." && pwd)"
export LEAN_PROJECT_PATH="$project_dir"
export UV_CACHE_DIR="$project_dir/.harness/cache/uv"
export LEAN_LOOGLE_CACHE_DIR="$project_dir/.harness/cache/loogle"
export LEAN_LOG_LEVEL=WARNING
cd "$project_dir"
exec uv run --project "$project_dir/harness/lsp" --locked lean-lsp-mcp "$@"
