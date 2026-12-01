```python
from pathlib import Path
p=Path("dc_search.py")
print(p.resolve(),p.exists())
if p.exists():
    exec(p.read_text())
    for r in (5,6,7,9):
        for q in (2,7,101):
            print(r,q,data(geometry(r,q)))
    print("truncated direct sum:", data(dsum(geometry(4,3),geometry(4,1),6)))
```
