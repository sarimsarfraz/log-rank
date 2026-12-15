# Source from the project root to keep downloads and temporary files local.
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export MATHLIB_CACHE_DIR="$PWD/.lake/cache"
export TMPDIR="$PWD/.lake/tmp/"
export XDG_CACHE_HOME="$PWD/.lake/xdg"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$MATHLIB_CACHE_DIR" "$TMPDIR" "$XDG_CACHE_HOME"
