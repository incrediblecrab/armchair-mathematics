```python
from pathlib import Path
import subprocess
import time

work = Path("/tmp/tprop4_twoexc_nmqb6t7b")
deadline = time.monotonic() + 275

# Try the other opposite-sign order first. Keep each completed bank separate
# so its labeled transitions can be verified independently from its words.
for c, e in [(32, 33), (33, 33), (32, 32)]:
    remaining = int(deadline - time.monotonic())
    if remaining < 35:
        print("DEFER", (c, e), flush=True)
        break
    name = f"one{c}_{e}"
    if (work / f"{name}.words").exists():
        print("ALREADY CLOSED", name, flush=True)
        continue
    print("RUN", name, "budget_sec", remaining - 7, flush=True)
    subprocess.run(
        ["./close", str(c), str(e), str(remaining - 7)],
        cwd=work, check=True, timeout=remaining
    )
    obstruction = work / "uniform_empty.txt"
    if obstruction.exists():
        word = [b - ord("A") for b in obstruction.read_bytes().rstrip(b"\n")]
        print("UNIFORM OBSTRUCTION ONLY", word, flush=True)
        break
    if not (work / f"{name}.words").exists():
        print("INCOMPLETE", name, flush=True)
        break
```
