```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="p8c4_five_", dir=".")).resolve()
source = r'''
from itertools import combinations
from pathlib import Path
from threading import Timer
from time import monotonic
import hashlib, json
from pysat.solvers import Solver

N = 24
D = Path(__file__).resolve().parent
E = {p:t for t,p in enumerate(combinations(range(N),2),1)}

def instance(y):
    f = []
    top = len(E)
    def fresh():
        nonlocal top
        top += 1
        return top

    # L[k,i,j]: a red k-path in [i,j] starts at i, then goes right.
    # R[k,i,j]: it starts at j, then goes left. Only implications needed.
    L, R = {}, {}
    for k in range(2,8):
        for d in range(k-1,N):
            for i in range(N-d):
                j = i+d
                l = L[k,i,j] = fresh()
                r = R[k,i,j] = fresh()
                b = E[i,j]
                if k == 2:
                    f.extend(([b,l],[b,r]))
                else:
                    f.extend(([b,-R[k-1,i+1,j],l],[b,-L[k-1,i,j-1],r]))
                    f.extend(([-l,L[k-1,i,j]],[-r,R[k-1,i,j]]))
                if d >= k:
                    f.extend(([-L[k,i,j-1],l],[-R[k,i+1,j],r]))
    for i,j in E:
        if j-i >= 7:
            f.extend(([E[i,j],-R[7,i+1,j]],[E[i,j],-L[7,i,j-1]]))

    # A two-step blue path i->k precludes both a common blue successor
    # and a common blue predecessor of i,k (each would close a C4).
    for i,k in E:
        if k-i < 2:
            continue
        t = fresh()
        for j in range(i+1,k):
            f.append([-E[i,j],-E[j,k],t])
        for h in range(i):
            f.append([-t,-E[h,i],-E[h,k]])
        for h in range(k+1,N):
            f.append([-t,-E[i,h],-E[k,h]])

    left, right = [], []
    for u in range(1,y):
        t = fresh()
        left.append(t)
        f.extend(([-t,E[u,y]],[-t]+[E[x,u] for x in range(u)]))
    for v in range(y+1,N-1):
        t = fresh()
        right.append(t)
        f.extend(([-t,E[y,v]],[-t]+[E[v,z] for z in range(v+1,N)]))
    f.extend((left,right))
    return top,f

def certify_sat(y,model):
    positive = set(t for t in model if t>0)
    blue = {p for p,t in E.items() if t in positive}
    def B(i,j):
        return (min(i,j),max(i,j)) in blue
    path = (0,7,1,6,2,5,3,4)
    nd = nr = nc = n8 = n4 = 0
    for s in combinations(range(N),8):
        n8 += 1
        nd += all(not B(s[i],s[j]) for i,j in zip(path,path[1:]))
        nr += all(not B(s[7-i],s[7-j]) for i,j in zip(path,path[1:]))
    for a,b,c,d in combinations(range(N),4):
        n4 += 1
        nc += B(a,b) and B(b,c) and B(c,d) and B(a,d)
    anchor = next((x,u,y,v,z) for x,u in combinations(range(y),2)
                  for v,z in combinations(range(y+1,N),2)
                  if B(x,u) and B(u,y) and B(y,v) and B(v,z))
    assert (n8,n4,nd,nr,nc)==(735471,10626,0,0,0)
    bits = ''.join('1' if p in blue else '0' for p in E)
    data = dict(y=y,anchor=anchor,lex_blue_bits=bits,red_direct=nd,
                red_reflected=nr,blue_cycles=nc,n8=n8,n4=n4)
    (D/'coloring.json').write_text(json.dumps(data))
    print('CERTIFIED SAT',data,flush=True)

def run(y,seconds,engine='g4'):
    top,f = instance(y)
    base = D/f'y{y:02d}'
    start = monotonic()
    with Solver(name=engine,bootstrap_with=f,with_proof=True) as s:
        timer = Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print('y',y,'vars',top,'clauses',len(f),'answer',ans,
              'seconds',round(monotonic()-start,2),'conflicts',
              s.accum_stats()['conflicts'],flush=True)
        if ans is True:
            certify_sat(y,s.get_model())
        elif ans is False:
            proof = s.get_proof()
            assert proof and proof[-1].strip()=='0'
            with base.with_suffix('.drup').open('wb') as out:
                for line in proof:
                    out.write((line.rstrip()+'\n').encode())
            with base.with_suffix('.cnf').open('w') as out:
                print('p cnf',top,len(f),file=out)
                for c in f:
                    print(*c,0,file=out)
            print('saved proof',base.name,len(proof),'lines',flush=True)
        return ans
'''
(work/"search.py").write_text(source)
import importlib.util
spec = importlib.util.spec_from_file_location("midpoint_search",work/"search.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
print("work",work,flush=True)
for y in (2,11,3,10,4,9,5,8,6,7):
    if m.run(y,22) is True:
        break
```
