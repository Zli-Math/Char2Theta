#!/usr/bin/env bash
set -euo pipefail
project_dir="$(cd "$(dirname "$0")/.." && pwd)"
tool="${1:?usage: lean4-tool.sh lean4-skills-TOOL [ARGS...]}"
shift
case "$tool" in
  lean4-skills-*) ;;
  *) echo "Expected an upstream lean4-skills-* wrapper" >&2; exit 2 ;;
esac
case "$tool" in *[!a-zA-Z0-9-]*) echo "Invalid tool name" >&2; exit 2 ;; esac
export PYTHONDONTWRITEBYTECODE=1
exec "$project_dir/harness/vendor/lean4-skills/bin/$tool" "$@"
