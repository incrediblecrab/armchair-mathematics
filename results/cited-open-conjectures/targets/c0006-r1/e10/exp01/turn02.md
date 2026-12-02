```python
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import os, shutil, time
from pysat.solvers import Cadical195

old = Path("/tmp/mc5-ap7-hsf_9k1i")
prior = (old/"base.cnf").is_file()
work = old if prior else Path(mkdtemp(prefix="mc5-ap7-"))
W = "0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000"
def edges(n):
    return {p:i for i,p in enumerate(combinations(range(n),2),1)}
E = edges(27)

def regenerate():
    n = 27
    F, P, A, O, D, I = [], {}, {}, {}, {}, {}
    nv = len(E)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def step(prev,*term):
        if prev is None and len(term)==1:
            return term[0]
        v = fresh()
        if prev is not None:
            F.append([-prev,v])
        F.append([-x for x in term]+[v])
        return v
    for i,j in E:
        if j-i>=2 and (i>=2 or j<=n-3):
            p = P[i,j] = fresh()
            for u in range(i+1,j):
                F.append([-E[i,u],-E[u,j],p])
    for i,j in E:
        for h in range(i+2,j-1):
            F.append([-E[i,j],-P[i,h],-P[h,j]])
    for g in range(6,n):
        prev = None
        for b in range(1,g-4):
            prev = A[b,g] = step(prev,-E[b-1,g])
    for b in range(1,n-5):
        prev = None
        for g in range(n-1,b+4,-1):
            prev = O[b,g-1] = step(prev,A[b,g],-E[b,g])
    for e in range(4,n-2):
        prev = None
        for c in range(e-2,1,-1):
            prev = D[c,e] = step(prev,-E[c+1,e])
    for c in range(2,n-4):
        prev = None
        for e in range(c+2,n-2):
            prev = I[c,e+1] = step(prev,D[c,e],-E[c,e])
    for f in range(5,n-1):
        prev = None
        for b in range(1,f-3):
            prev = step(prev,O[b,f],-E[b,f])
            F.append([-prev,E[b+1,f],-I[b+1,f]])
    return ("p cnf %d %d\n"%(nv,len(F))+
            "".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
raw = (work/"base.cnf").read_bytes() if prior else regenerate()
assert sha256(raw).hexdigest()=="39fc8520d49ce150992e7f51b0d3a3ed6c5a127dc8dea6f507e915b9d3bc57f3"
if not prior:
    (work/"base.cnf").write_bytes(raw)
F = [list(map(int,line.split()[:-1])) for line in raw.splitlines()[1:]]
print("work",work,"previous files available",prior,
      "tools",{k:shutil.which(k) for k in ("kissat","cadical","drat-trim","g++")},flush=True)

def count(bits,n):
    r = dict(zip(combinations(range(n),2),map(int,bits),strict=True))
    red = sum(r[a,b] and r[b,c] and r[c,d] and r[d,e] and r[a,e]
              for a,b,c,d,e in combinations(range(n),5))
    blue = sum(not(r[a,g] or r[b,g] or r[b,f] or r[c,f] or r[c,e] or r[d,e])
               for a,b,c,d,e,f,g in combinations(range(n),7))
    return red,blue

# Place the extra vertex beside the vertex whose blue twin introduces the
# fewest forbidden copies. This selects phases only, not a clause or assumption.
r26 = dict(zip(edges(26),W,strict=True))
best = None
for t in range(26):
    labels = list(range(26))
    labels.insert(t,t)
    bits = "".join("0" if labels[i]==labels[j] else r26[labels[i],labels[j]] for i,j in E)
    # A red cycle cannot use both consecutive blue twins. Any new blue
    # obstruction must use both, so only 5 other vertices need be chosen.
    other = [i for i in range(27) if i not in (t,t+1)]
    arr = [[False]*27 for _ in range(27)]
    for (i,j),bit in zip(E,bits):
        arr[i][j] = bit=="1"
    bad = 0
    for q in combinations(other,5):
        a,b,c,d,e,f,g = sorted((*q,t,t+1))
        bad += not(arr[a][g] or arr[b][g] or arr[b][f] or arr[c][f] or arr[c][e] or arr[d][e])
    if best is None or bad<best[0]:
        best = bad,t,bits
bad,t,bits = best
print("minimum-copy twin phase hint, original vertex 1-based",t+1,
      "full direct counts",count(bits,27),flush=True)
assert count(bits,27)==(0,bad)
if not bad:
    print("SAT lex 1=red",bits,flush=True)
else:
    s = Cadical195(bootstrap_with=F,with_proof=True)
    s.set_phases([v if bit=="1" else -v for v,bit in zip(E.values(),bits)])
    clock = time.monotonic()
    ans = None
    chunks = 0
    while ans is None and time.monotonic()-clock<239:
        s.conf_budget(30000)
        ans = s.solve_limited()
        chunks += 1
        if chunks%12==0:
            print("elapsed",round(time.monotonic()-clock,1),"conflicts",
                  s.accum_stats()["conflicts"],flush=True)
    print("unrestricted CaDiCaL195",ans,"seconds",round(time.monotonic()-clock,2),
          s.accum_stats(),flush=True)
    if ans is True:
        m = set(s.get_model())
        result = "".join("1" if v in m else "0" for v in E.values())
        print("SAT lex 1=red",result,"direct (red/80730, blue/888030)",count(result,27),flush=True)
        assert count(result,27)==(0,0)
        s.delete()
    elif ans is False:
        fd = os.dup(s.prfile.fileno())
        s.delete()
        with os.fdopen(fd,"rb") as pf, (work/"cadical.drat").open("wb") as out:
            pf.seek(0)
            shutil.copyfileobj(pf,out)
        p = work/"cadical.drat"
        with p.open("rb") as pf:
            first = pf.read(40)
            pf.seek(max(0,p.stat().st_size-45))
            print("proof for independent check",p,p.stat().st_size,first,pf.read(),flush=True)
    else:
        s.delete()
```
