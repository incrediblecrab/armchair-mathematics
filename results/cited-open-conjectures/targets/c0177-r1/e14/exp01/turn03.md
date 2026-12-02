```python
from pathlib import Path
import subprocess, time

work = Path("packing20-lnki6ls1")
source = work / "census.cpp"
if not source.is_file():
    print("Census source did not persist; local entries:", sorted(p.name for p in Path(".").iterdir()))
else:
    text = source.read_text()
    old = "e[c]&=~b[max(1,c)][i]"
    assert text.count(old) == 1
    source.write_text(text.replace(old, "e[c]&=~b.b[max(1,c)][i]"))
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "census.cpp", "-o", "census"],
                   cwd=work, check=True)
    t = time.monotonic()
    subprocess.run(["./census", "4", "19"], cwd=work, check=True)
    print("seconds through 19:", round(time.monotonic() - t, 2))
```
