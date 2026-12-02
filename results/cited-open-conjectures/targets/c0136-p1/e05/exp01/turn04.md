```python
from pathlib import Path
import subprocess, time

work = Path("dvv23-_1n5gxta").resolve()
assert (work / "scan").is_file(), "Genus-15 checkpoint unavailable"
start = time.monotonic()
try:
    r = subprocess.run(["./scan", "23"], cwd=work, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=282)
    print(r.stdout, flush=True)
    r.check_returncode()
    rows = [line.split() for line in r.stdout.splitlines() if " hist " in line]
    assert len(rows) == 2
    for row in rows:
        counts = list(map(int, row[2:row.index("witness")]))
        assert sum(counts) == 2323520
        print("prime", row[0], "total", sum(counts), "maximum", len(counts)-1)
except subprocess.TimeoutExpired as e:
    print("Time limit; completed tables are checkpointed.")
    print((e.stdout or b"").decode())
print("elapsed", round(time.monotonic()-start, 2), flush=True)
```
