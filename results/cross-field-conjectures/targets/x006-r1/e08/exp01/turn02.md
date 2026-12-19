```python
from pathlib import Path
import sys, json, time
work = Path("/tmp/tprop1_dfdts3ds")
sys.path.insert(0,str(work))
from engine import search
base = list(map(tuple,json.loads((work/"base.json").read_text())))
runs = [
    ("whole", (((1,1),(1,0)),)*3, 100),
    ("middle", (((4,3),(5,3)),)*3, 45),
    ("uptotwo", (((1,1),(2,1)),)*3, 55),
    ("abovetwo", (((2,1),(1,0)),)*3, 45),
    ("heterogeneous", tuple((x,x) for x in ((5,4),(2,1),(9,1))), 28)
]
for name,box,budget in runs:
    t = time.monotonic()
    words,info = search(box,base,expand=True,seconds=budget,cap=1800,depth=16)
    (work/(name+".json")).write_text(json.dumps(words))
    print(name,info,"elapsed",round(time.monotonic()-t,1),flush=True)
```

