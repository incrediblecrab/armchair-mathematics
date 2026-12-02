```python
from pathlib import Path
p=Path("legpack73_v2.py")
assert p.is_file(),("missing previous computation",str(Path.cwd()))
exec(compile(p.read_text(),str(p),"exec"))

src=r'''
from math import lcm
from itertools import combinations, combinations_with_replacement
from functools import cache
from fractions import Fraction

@cache
def geometry(k):
    pairs=list(combinations(range(k),2))
    ix={p:i for i,p in enumerate(pairs)}
    rows=[]
    for b in range(2,k):
        for B in combinations(range(k),b):
            idx=tuple(ix[p] for p in combinations(B,2))
            rows.append((B,idx,sum(1<<j for j in idx)))
    return pairs,rows

@cache
def costs(n,legs):
    g=delta(n,legs)
    return tuple((-1)**j*ev(g,t) for j,t in enumerate(separators(n)))

def problem(s):
    k=len(s); n=sum(s)
    pairs,rows=geometry(k)
    E=empty(tuple(sorted(s)))
    v=tuple((-1)**j*ev(E,t) for j,t in enumerate(separators(n)))
    allc=[costs(n,tuple(sorted(s[i] for i in B))) for B,_,_ in rows]
    return v,allc

def optimum(k,v,c,j):
    pairs,rows=geometry(k)
    m=len(pairs); scale=lcm(*(b*(b-1)//2 for b in range(3,k)))
    pc=[min(0,q[j]) for q in c[:m]]
    initial=v[j]+sum(pc)
    items=[]
    for (B,idx,mask),q in zip(rows[m:],c[m:]):
        gain=sum(pc[i] for i in idx)-q[j]
        if gain>0:
            items.append((gain*(scale//len(idx)),gain,mask,B))
    items.sort(reverse=True)
    best=0; choice=(); nodes=0
    def search(candidates,free,profit,chosen):
        nonlocal best,choice,nodes
        nodes+=1
        if profit>best:
            best=profit; choice=chosen
        if not candidates: return
        need=(best-profit)*scale
        if candidates[0][0]*free.bit_count()<=need: return
        # Exact fractional packing bound. Each remaining pair pays its
        # largest remaining scaled gain-per-pair, even if mutually incompatible.
        charged=0; upper=0
        for rate,gain,mask,B in candidates:
            new=mask & ~charged
            upper+=rate*new.bit_count()
            charged|=mask
        if upper<=need: return
        for i,(rate,gain,mask,B) in enumerate(candidates):
            if rate*free.bit_count()<=(best-profit)*scale: break
            search([r for r in candidates[i+1:] if not r[2]&mask],free^mask,profit+gain,chosen+(B,))
    search(items,(1<<m)-1,0,())
    used={p for B in choice for p in combinations(B,2)}
    blocks=choice+tuple(p for p,q in zip(pairs,pc) if q<0 and p not in used)
    return initial-best,blocks,nodes

def verify(s,j,value,blocks):
    assert all(len(set(A)&set(B))<=1 for A,B in combinations(blocks,2))
    assert value==(-1)**j*ev(gamma(s,blocks),separators(sum(s))[j])

def profile_test(s,check=True):
    k=len(s); v,c=problem(s); out=[]
    for j in range(len(v)):
        w,B,nodes=optimum(k,v,c,j)
        if check: verify(s,j,w,B)
        out.append((Fraction(w,v[j]),j,tuple(sorted(map(len,B),reverse=True)),B,nodes))
    return out
'''
path=Path("legpack73_opt.py")
if not path.exists():
    with path.open("x") as f: f.write(src)
assert path.read_text()==src
exec(compile(src,str(path),"exec"))

for s in [(3,3,3,3),(3,3,3,4,7),(3,4,5,6,7,8),(3,)*7,(3,3,4,4,4,6,6),(3,)*8,(3,3,3,4,4,5,5,6),(3,)*9,(3,3,3,3,4,4,4,4,4)]:
    out=profile_test(s)
    ratio,j,shape,B,_=min(out)
    print(s,"signs",len(out),"minimum normalized",float(ratio),"> 0:",ratio>0,
          "at",j,str(separators(sum(s))[j]),"optimal shape(s)",sorted({r[2] for r in out}),
          "total nodes",sum(r[-1] for r in out),flush=True)
    if s==(3,)*7:
        print("Fano-size exact minimum:",str(ratio),"blocks",B,
              "separators",list(map(str,separators(sum(s)))),flush=True)
```

