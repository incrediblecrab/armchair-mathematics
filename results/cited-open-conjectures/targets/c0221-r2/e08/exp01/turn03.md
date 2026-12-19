```python
from pathlib import Path
import sys, time, json
root = Path.cwd()
sys.path.insert(0, str(root))
print("Matrix builder present:", (root / "h35.py").is_file(), flush=True)
if (root / "h35.py").is_file():
    import h35
    state = root / "h35_done.json"
    done = json.loads(state.read_text()) if state.exists() else {}
    first = [(5,4,3,2,1), (13,1,1), (12,2,1), (11,3,1), (10,4,1)]
    started = time.monotonic()
    for lam in dict.fromkeys(first + list(h35.shapes(15)) + list(h35.shapes(18))):
        key = str(lam)
        if key in done:
            continue
        t = time.monotonic()
        result = h35.run(lam)
        done[key] = result
        state.write_text(json.dumps(done))
        if lam in first or any(n > k for _, n, k, _, _ in result) or len(done) % 20 == 0:
            print(len(done), lam, result, "seconds", round(time.monotonic()-t, 2), flush=True)
        if time.monotonic() - started > 200:
            break
    print("Completed shapes:", len(done), flush=True)
```
