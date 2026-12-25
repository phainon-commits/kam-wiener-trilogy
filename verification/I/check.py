"""Run the standalone Paper I arithmetic checks (Python 3.10 or newer)."""
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys
from time import perf_counter


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10 or newer without -O.")
    start = perf_counter()
    print("UTC start", datetime.now(timezone.utc).isoformat(), flush=True)
    folder = Path(__file__).resolve().parent
    for name in ("coefficients.py", "envelopes.py", "radius.py"):
        print(f"--- {name} ---", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(folder/name)], check=True)
    print("UTC end", datetime.now(timezone.utc).isoformat(),
          f"elapsed {perf_counter()-start:.3f} s", flush=True)


if __name__ == "__main__":
    main()

