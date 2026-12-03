```python
import sys, time, pickle
from pathlib import Path
from math import comb, factorial

start = time.monotonic()
work = Path("/tmp/lis_exact_pzw7fogp")
sys.path.insert(0, str(work))
import experiment as e

A = e.rows(513)
with (work/"rows289.pkl").open("rb") as f:
    assert A[:290] == pickle.load(f)

# Independent high-degree checks where the first row is at least half the shape.
def W(n, t):
    return sum((-1)**(t-l) * factorial(l) * comb(n,l)**2 * comb(2*n-2*l-1,t-l)
               for l in range(t+1))

for n in (290, 352, 416, 480, 512, 513):
    for t in (2, 8, 24, 49, 64):
        assert A[n][n-t] == W(n,t)
with (work/"rows513.pkl").open("wb") as f:
    pickle.dump(A,f)
print("rows through 513; prefix and 30 high-degree checks agree; seconds",
      round(time.monotonic()-start,2), flush=True)

driver = '''
import pickle, time
from pathlib import Path
import experiment as e

def advance(work, A, deadline):
    path = work/"slabs.pkl"
    if path.exists():
        with path.open("rb") as f:
            slabs = pickle.load(f)
    else:
        slabs = [(193,288,13872,5801568,5746080)]
    lo = slabs[-1][1]+1
    while lo <= 512 and time.monotonic() < deadline:
        hi = min(512,32*((lo+31)//32))
        end,pairs,degrees,positive = e.sweep(A,lo,hi,deadline)
        expected = sum(n-96 for n in range(lo,end+1))
        if end < lo or pairs != expected:
            print("stopping after possible hit; last previously saved n",lo-1,flush=True)
            return
        assert degrees == sum((n-96)*(97+3*n+2)//2 for n in range(lo,end+1))
        slabs.append((lo,end,pairs,degrees,positive))
        with path.open("wb") as f:
            pickle.dump(slabs,f)
        print("last fully checked n; cumulative pairs, degrees, positives, zeros:",
              end,sum(a[2] for a in slabs),sum(a[3] for a in slabs),
              sum(a[4] for a in slabs),sum(a[3]-a[4] for a in slabs),flush=True)
        lo = end+1
'''
(work/"advance.py").write_text(driver)
from advance import advance
advance(work,A,start+250)
```
