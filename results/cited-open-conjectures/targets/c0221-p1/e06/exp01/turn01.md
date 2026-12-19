```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="three_row_rank_"))
src = r'''
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import cache
from math import gcd
from time import monotonic

# A flag minor uses the first h rows and the indicated h columns.
cols = [c for h in (3,2,1) for c in combinations(range(5),h)]
idx = {c:i for i,c in enumerate(cols)}
ok = [[len(a)>=len(b) and all(x<=y for x,y in zip(a,b))
       for b in cols] for a in cols]
available = {h:[i for i,c in enumerate(cols) if len(c)==h and 4 not in c]
             for h in (1,2,3)}
def tableaux(lam):
    heights = [sum(z>j for z in lam) for j in range(lam[0])]
    def gen(t):
        if len(t)==len(heights):
            yield t
        else:
            for i in available[heights[len(t)]]:
                if not t or ok[t[-1]][i]:
                    yield from gen(t+(i,))
    yield from gen(())

# For straightening TWO minors only, exponents fit in 2 bits.
def digit(h,j):
    return 1 << (2*(14-5*h-j))
@cache
def minor(i):
    c=cols[i]
    return {sum(digit(h,j) for h,j in enumerate(p)):
            (-1)**sum(x>y for x,y in combinations(p,2)) for p in permutations(c)}
@cache
def pairpoly(i,j):
    v=Counter()
    for a,x in minor(i).items():
        for b,y in minor(j).items(): v[a+b]+=x*y
    return {a:x for a,x in v.items() if x}
@cache
def pair(i,j):
    f=pairpoly(i,j).copy()
    out=[]
    while f:
        d=max(f); w=f[d]
        rows=[[j for j in range(5) for _ in range((d//digit(h,j))%4)]
              for h in range(3)]
        a,b=(idx[tuple(row[u] for row in rows if len(row)>u)] for u in range(2))
        pol=pairpoly(a,b)
        assert ok[a][b] and max(pol)==d and pol[d]==1
        out.append((a,b,w))
        for k,x in pol.items():
            f[k]=f.get(k,0)-w*x
            if not f[k]: del f[k]
    return out
@cache
def straight(t):
    for h,(i,j) in enumerate(zip(t,t[1:])):
        if not ok[i][j]:
            rest=t[:h]+t[h+2:]; v=Counter()
            for a,b,w in pair(i,j):
                for u,x in straight(tuple(sorted(rest+(a,b)))):
                    v[u]+=w*x
            return tuple((u,x) for u,x in v.items() if x)
    return ((t,1),)

@cache
def replaced(i,j):
    c=cols[i]
    return idx[tuple(x for x in c if x!=j)+(4,)], (-1)**(len(c)-1-c.index(j))
from math import comb
def transfer(t,j,s):
    # Choose the minors in which X_j supplies its tY term.
    groups=[(i,h) for i,h in Counter(t).items() if j in cols[i]]
    fixed=tuple(i for i in t if j not in cols[i])
    v=Counter()
    def choose(pos,remain,word,coef):
        if pos==len(groups):
            if remain==0:
                for u,x in straight(tuple(sorted(word))): v[u]+=coef*x
            return
        i,h=groups[pos]; ii,sgn=replaced(i,j)
        for k in range(min(h,remain)+1):
            choose(pos+1,remain-k,word+(i,)*(h-k)+(ii,)*k,
                   coef*comb(h,k)*sgn**k)
    choose(0,s,fixed,1)
    return {u:x for u,x in v.items() if x}
def blocks(m,lam):
    by=defaultdict(list)
    for t in tableaux(lam):
        c=tuple(sum(j in cols[i] for i in t) for j in range(4))
        r=tuple(z%m for z in c)
        if r==tuple(sorted(r)) and r[0]==0<r[-1]: by[r].append((t,c))
    return by
def pencil(m,tc):
    rows=defaultdict(dict)
    for col,(t,c) in enumerate(tc):
        for j,z in enumerate(c):
            for s in (m,2*m):
                if z<s: continue
                for u,x in transfer(t,j,s).items():
                    assert col not in rows[u]
                    rows[u][col]=(x,z-s)
    return rows

def elim(rows,n,q=0,p=0,want=False):
    # Fraction-free primitive integer rows if p=0, finite field otherwise.
    piv={}; selected=[]
    for u,row in sorted(rows.items(),key=lambda z:(len(z[1]),z[0])):
        v={i:x*(1+q*d) for i,(x,d) in row.items()}
        if p: v={i:z%p for i,z in v.items() if z%p}
        else: v={i:z for i,z in v.items() if z}
        while v:
            i=min(v); z=v[i]
            if i not in piv:
                if p:
                    a=pow(z,-1,p); v={j:(a*y)%p for j,y in v.items()}
                else:
                    g=gcd(*v.values())*(1 if z>0 else -1)
                    if g!=1: v={j:y//g for j,y in v.items()}
                piv[i]=v; selected.append((u,i))
                break
            b=piv[i]
            if p:
                for j,y in b.items():
                    h=(v.get(j,0)-z*y)%p
                    if h: v[j]=h
                    else: v.pop(j,None)
            else:
                g=gcd(b[i],z); a=b[i]//g; k=z//g
                if a!=1: v={j:a*y for j,y in v.items()}
                for j,y in b.items():
                    h=v.get(j,0)-k*y
                    if h: v[j]=h
                    else: v.pop(j,None)
                if v:
                    g=gcd(*v.values())
                    if g>1: v={j:y//g for j,y in v.items()}
        if len(piv)==n: break
    return selected if want else len(piv)
def shapes(m):
    return [(u,v,w) for u in range(2*m,3*m) for v in range(2,u+1)
            for w in range(1,v+1)]
def scan(m,ls):
    start=monotonic(); stats=Counter(); interesting=[]; example=[]
    for lam in ls:
        for r,tc in blocks(m,lam).items():
            n=len(tc); rows=pencil(m,tc)
            R=elim(rows,n,p=1009)
            if R<n: R=elim(rows,n)
            stats["blocks"]+=1; stats["columns"]+=n
            if R==n:
                stats["full"]+=1
                continue
            S=elim(rows,n,q=7,p=1009)
            stats["deficient"]+=1; stats["classical_nullity_sum"]+=n-R
            has2=any(sum(4 in cols[i] for i in u)==2*m for u in rows)
            stats["deficient_with_double"]+=int(has2)
            if has2: example.append((n-R,lam,r,len(rows),n,R,S))
            if S!=R: interesting.append((lam,r,len(rows),n,R,S))
        straight.cache_clear()
    print("m",m,"seconds",round(monotonic()-start,2),dict(stats),
          "unequal screens",interesting,"largest nullities with double",
          sorted(example,reverse=True)[:5],flush=True)
'''
(work/"search.py").write_text(src)
print("work:",work,flush=True)
exec(compile(src,"search.py","exec"))
scan(2,shapes(2))
```
