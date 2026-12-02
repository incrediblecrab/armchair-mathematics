```python
from pathlib import Path
from time import monotonic
import json, subprocess, sys

root = Path("prime_shell_baychhyj").resolve()
assert (root / "driver.py").is_file() and (root / "join.so").is_file(), root
end = monotonic() + 265
for n in (8194, 8195):
    remaining = end - monotonic()
    if remaining < 8:
        break
    state = root / f"state{n}.json"
    if state.exists():
        i, w, parents, bucket, pending = json.loads(state.read_text())
        print("RESUME", n, "width", w, "parents", len(parents),
              "bucket", bucket, "pending", len(pending), flush=True)
    proc = subprocess.run(
        [sys.executable, "-u", str(root / "driver.py"), str(n), str(remaining - 4)],
        stdout=subprocess.PIPE, text=True, check=True
    )
    lines = proc.stdout.splitlines()
    with (root / f"log{n}.txt").open("a") as log:
        log.write(proc.stdout)
    shells = [s for s in lines if s.startswith("DONE ")]
    print("n", n, "completed shells this run", len(shells), flush=True)
    for j, s in enumerate(shells):
        if j == 0 or j == len(shells)-1 or j % 40 == 0 or int(s.split()[5]) > 10:
            print(s)
    for s in lines:
        if not s.startswith("DONE "):
            print(s, flush=True)
    if not any(s.startswith("EXACT CENTER COMPLETE") for s in lines):
        break
```
