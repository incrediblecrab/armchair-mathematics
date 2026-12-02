```python
import sys, pathlib, json, time, inspect, collections
work = pathlib.Path("/tmp/ddcut_1_4dq_qq")
sys.path.insert(0, str(work))
import search as S

# Compare the symbolic test with literal enumeration, including lengths
# with genuine unequal offsets. Pin m so one hit cannot mask a missed cut.
src = inspect.getsource(S.search).replace(
    "def search(n,k,side,seconds=1.0,conflicts=1200):",
    "def pinned(n,k,side,m0,seconds=3,conflicts=50000):"
).replace("        D=[", """        for i,v in enumerate(P):
            f.add(v if (m0>>(p-1-i))&1 else -v)
        D=[""").replace("                result=certify(n,k,m)", "                return 'S'\n                result=certify(n,k,m)")
ns = dict(vars(S))
exec(src, ns)
pinned = ns["pinned"]
checked = collections.Counter()
for n in (6, 9, 10, 12, 15):
    cs = sorted(t for t in range(1<<n) if min(S.ranks(t,n))==t)
    occupied = {}
    for a,b in zip(cs,cs[1:]):
        k = (a^b).bit_length()-1
        m = a>>(k+1)
        c = (2*m+1)<<k
        occupied[k,m] = (c-1-a,b-c)
    for (k,m),(i,j) in occupied.items():
        for side in (0,1):
            u,v = (i,j) if side==0 else (j,i)
            want = "S" if u<v and u<=31 else "U"
            if n>10 and want=="U" and ((121*m+13*k+side)%41): continue
            got = pinned(n,k,side,m)
            assert got==want, (n,k,m,side,i,j,got,want)
            checked[want] += 1
print("fixed-cut enumeration agrees:",dict(checked),flush=True)

results = json.loads((work/"results.json").read_text())
todo = sorted((tuple(map(int,key.split(","))) for key,r in results.items() if r=="?"),
              key=lambda a:(a[1],a[0],a[2]))
start=time.monotonic()
for n,k,side in todo:
    if time.monotonic()-start>246: break
    res = S.search(n,k,side,3.8,18000)
    results[f"{n},{k},{side}"]=res
    if isinstance(res,dict): print("HIT",res,flush=True)
    (work/"results.json").write_text(json.dumps(results))
for n in (43,47,53):
    for side in (0,1):
        print(n,("left","right")[side],"remaining k",
              [k for k in range(n) if results[f"{n},{k},{side}"]=="?"])
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
