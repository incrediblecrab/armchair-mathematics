```python
import sys, time, pickle
from pathlib import Path
from collections import Counter, defaultdict

work = Path("/tmp/trace10_lqm5dvly")
sys.path.insert(0, str(work))
import search10 as z

start = time.monotonic()
hist = defaultdict(Counter)
shat = defaultdict(Counter)
arity = defaultdict(Counter)
live_examples = {}

def census(a, cells, path):
    d = len(path)
    w, h, branch = z.examine(a, cells)
    hist[d][w] += 1
    if branch is None:
        return
    s, ts = branch
    shat[d][h] += 1
    arity[d][len(ts)] += 1
    if d == 4:
        if w not in live_examples:
            live_examples[w] = path
        return
    for t in ts:
        census(z.delete(a, s, t), z.split(cells, s, t), path + ((s,t),))

census(z.root, z.cells0, ())
print("Exhaustive depth 4:", sorted(hist[4].items()), flush=True)
print("Depth 4 nodes, live, shattered range, child count:",
      sum(hist[4].values()), sum(shat[4].values()),
      (min(shat[4]),max(shat[4])), sum(k*v for k,v in arity[4].items()),
      flush=True)

runner = work / "dfs10.py"
runner.write_text(r'''
import time, pickle
from collections import Counter
import search10 as z

def run(statefile, seconds, seed=()):
    if statefile.exists():
        with statefile.open("rb") as f:
            stack, nodes, prunes, tested, last = pickle.load(f)
    else:
        stack, nodes, prunes, tested, last = [seed], Counter(), Counter(), Counter(), None
    start = time.monotonic()
    initial = sum(nodes.values())
    while stack and time.monotonic()-start < seconds:
        path = stack.pop()
        a, cells = z.root, z.cells0
        for s,t in path:
            a = z.delete(a,s,t)
            cells = z.split(cells,s,t)
        w,h,branch = z.examine(a,cells)
        nodes[len(path)] += 1
        if branch is None:
            prunes[w] += 1
        else:
            tested[h] += 1
            s,ts = branch
            stack.extend(path+((s,t),) for t in reversed(ts))
        last = path
    with statefile.open("wb") as f:
        pickle.dump((stack,nodes,prunes,tested,last),f)
    print("DFS",statefile.name,"new nodes",sum(nodes.values())-initial,
          "pending",len(stack),"exhausted",not stack,flush=True)
    print("nodes by depth",sorted(nodes.items()),"width-pruned",sorted(prunes.items()),
          "live",sum(tested.values()),"shattered range",
          (min(tested),max(tested)) if tested else None,flush=True)
    if stack:
        nxt = stack[-1]
        print("next path",nxt,"pending prefixes by depth",
              sorted(Counter(map(len,stack)).items()),flush=True)
    return not stack
''', encoding="ascii")

from dfs10 import run
width = min(live_examples)
seed = live_examples[width]
print("Exhaustive DFS starting at minimum-live-width depth-4 representative:",
      seed, "width", width, flush=True)
finished = run(work/"minbranch.pkl", max(1,270-(time.monotonic()-start)), seed)
if finished and time.monotonic()-start < 255:
    print("Starting unrestricted root DFS", flush=True)
    run(work/"rootdfs.pkl", 270-(time.monotonic()-start))
```
