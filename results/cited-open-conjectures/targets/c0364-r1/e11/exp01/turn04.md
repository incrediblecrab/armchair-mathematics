```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from hashlib import sha256
from math import gcd

@cache
def blocks(m,n):
    ends=[i+1 for i in range(n-1) if m>>i&1]+[n]
    return tuple(y-x for x,y in zip([0]+ends,ends))

@cache
def cost(m,n):
    return sum(k*(k-1)//2 for k in blocks(m,n))

@cache
def labels(m,n):
    return tuple(16**j for j,k in enumerate(blocks(m,n)) for _ in range(k))

def shifted(a,p,u):
    v=a>>1
    if p<6: v|=1<<p
    if p and u: v&=~(1<<(p-1))
    return v

@cache
def lr1(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return False
    cells=[(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def visit(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for t in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),len(b)-1))+1):
            if used[t]==b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; f[i,j]=t
            ans+=visit(k+1)
            del f[i,j]; used[t]-=1
            if ans>=2: break
        return ans
    return visit(0)==1

@cache
def horn(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        shapes={s:tuple(s[j]-j for j in reversed(range(r))) for s in S}
        masks={s:sum(1<<j for j in s) for s in S}
        areas=defaultdict(list)
        for s in S: areas[sum(shapes[s])].append(s)
        for i,j in product(S,repeat=2):
            for k in areas[sum(shapes[i])+sum(shapes[j])]:
                if lr1(shapes[i],shapes[j],shapes[k]):
                    H.add((masks[i],masks[j],masks[k]))
    return H

@cache
def subsets(row):
    d=defaultdict(list)
    for m in range(1,(1<<len(row))-1):
        d[sum(x for j,x in enumerate(row) if m>>j&1)].append(m)
    return dict(d)

# In block coordinates with the sign on the nu side understood, V is
# the tail trace and W the deleted singleton equality. Every linear
# form identically zero on the specified tail face is in span(V,W).
# Enumerate integral block multiplicities of the form alpha V + beta W.
@cache
def identities(ms,idx):
    sizes=tuple(blocks(m,7) for m in ms)
    if idx is None:
        den=gcd(*(v for side in sizes for v in side))
        return tuple(tuple(sum((t*v//den)*16**j for j,v in enumerate(side))
                           for side in sizes) for t in range(den+1))
    w=tuple(next(j for j in range(len(side)) if sum(side[:j+1])>i)
            for side,i in zip(sizes,idx))
    den=min(v for side,h in zip(sizes,w) for j,v in enumerate(side) if j!=h)
    T=sizes[0][w[0]]
    out=[]
    for k in range(den+1):
        for ell in range(T+1):
            beta=ell*den-k*T
            q=[[k*v+beta*(j==h) for j,v in enumerate(side)]
               for side,h in zip(sizes,w)]
            if all(0<=x<=den*v and x%den==0
                   for side,qs in zip(sizes,q) for v,x in zip(side,qs)):
                out.append(tuple(sum((x//den)*16**j for j,x in enumerate(qs)) for qs in q))
    return tuple(out)

def first_tight(rows,ids,skip=None):
    n=len(rows[0]); H=horn(n); maps=tuple(map(subsets,rows))
    for q in ids:
        choices=tuple(d.get(s,()) for d,s in zip(maps,q))
        for h in product(*choices):
            if h!=skip and h in H: return h
    return None

@cache
def primitive_bounds(ms,n):
    lo=max(0,(n-1)*(n-2)//2-sum(cost(m,n) for m in ms))
    # Homogeneous hive variations vanish on the boundary. Parallel
    # edge gradients interlace: b equal gradients on a boundary fix
    # b-1 on the next parallel, then b-2, etc. Count free components
    # of hive vertices after enforcing these exact equalities.
    vertices=[(i,j,n-i-j) for i in range(n+1) for j in range(n+1-i)]
    ids={v:j for j,v in enumerate(vertices)}
    par=list(range(len(vertices)))
    def find(i):
        while par[i]!=i:
            par[i]=par[par[i]]; i=par[i]
        return i
    def union(i,j):
        par[find(i)]=find(j)
    for v in vertices:
        if 0 in v: union(0,ids[v])
    # lambda: A->B, mu: B->C, nu: A->C
    for m,(a,b,c) in zip(ms,((0,1,2),(1,2,0),(0,2,1))):
        s=0
        for length in blocks(m,n):
            for t in range(1,length):
                for j in range(s,s+length-t):
                    v=[0]*3
                    v[a]=n-j-t; v[b]=j; v[c]=t
                    i=ids[tuple(v)]; v[a]-=1; v[b]+=1
                    union(i,ids[tuple(v)])
            s+=length
    hi=len({find(i) for i in par})-1
    assert lo<=hi,(ms,n,lo,hi)
    return lo,hi

def gaps(row):
    return sum(1<<i for i in range(len(row)-1) if row[i]!=row[i+1])

@cache
def child_bounds(rows,ids):
    n=len(rows[0])
    if n<=2: return (0,0)
    h=first_tight(rows,ids)
    if h is None: return primitive_bounds(tuple(map(gaps,rows)),n)
    L,R=[tuple(tuple(x for j,x in enumerate(row) if ((m>>j)&1)==b)
               for row,m in zip(rows,h)) for b in (1,0)]
    return tuple(x+y for x,y in zip(child_bounds(L,ids),child_bounds(R,ids)))

@cache
def fiber(ms,idx):
    rows=tuple(labels(m,7) for m in ms)
    ids=identities(ms,idx)
    expected=tuple(127^(1<<i) for i in idx) if idx is not None else None
    h=first_tight(rows,ids,expected)
    if h is not None:
        return None  # a second tail equality: impossible on this cell
    if idx is None: return primitive_bounds(ms,7)
    return child_bounds(tuple(row[:i]+row[i+1:] for row,i in zip(rows,idx)),ids)

def pairhorn(X,Y,Z):
    if any(len(set(S))!=2 for S in (X,Y,Z)): return False
    (a,b),(c,d),(e,f)=[(6-min(S),7-max(S)) for S in (X,Y,Z)]
    k=f-b-d
    return e==a+c-k and 0<=k<=min(a-b,c-d)

ties=tuple((x,y,x+y-7) for x in range(1,8) for y in range(8-x,8))
for u,v in combinations(ties,2):
    if u[1]!=v[1] and u[2]!=v[2]:
        assert any(pairhorn((s[0]-1,t[0]),(s[1],t[1]),(s[2],t[2]))
                   for s,t in ((u,v),(v,u)))

@cache
def opts(p,b,c):
    return (None,)+tuple(t for t in ties if t[0]==p+1 and
                         (t[1]==7 or b>>t[1]&1) and c>>(t[2]-1)&1)

@cache
def bounds(a,b,c,p,u,t):
    ms=(shifted(a,p,u),b>>1,c>>1)
    idx=None if t is None else (p,t[1]-1,t[2]-1)
    return fiber(ms,idx)

def main():
    good=[m for m in range(128) if cost(m,8)<=9]
    reasons=Counter(); survivors=Counter(); exact=Counter(); examples={}
    digest=sha256(); ns=na=0
    for a in good:
        ps=tuple(p for p in range(7) if a>>p&1)
        if not 2<=len(ps)<=3: continue
        flags=tuple(sum(v<<p for v,p in zip(f,ps)) for f in
                    product(*[(0,1) if p else (0,) for p in ps]))
        for b in good:
            if not b&1 or (a&1 and (b.bit_count()>3 or a>b)): continue
            for c in good:
                if cost(a,8)+cost(b,8)+cost(c,8)>13: continue
                ds=[max(0,15-cost(shifted(a,p,True),7)-cost(b>>1,7)-cost(c>>1,7)) for p in ps]
                active=False
                for pat in product(*(opts(p,b,c) for p in ps)):
                    if sum(1 if t else min(3,d+1) for t,d in zip(pat,ds))>3: continue
                    ts=[t for t in pat if t]
                    if any(u[1]!=v[1] and u[2]!=v[2] for u,v in combinations(ts,2)): continue
                    if len(ts)>=2:
                        u,v=ts[:2]
                        if u[1]==v[1]:
                            if b>>(u[1]-1)&1: continue
                        elif c>>u[2]&1: continue
                    anycell=False
                    for um in flags:
                        D=tuple(bounds(a,b,c,p,um>>p&1,t) for p,t in zip(ps,pat))
                        if None in D:
                            reasons["extra forced equality"]+=1; continue
                        wanted=((0,0,0),) if len(ps)==3 else ((0,1),(1,0))
                        if not any(all(lo<=v<=hi for v,(lo,hi) in zip(w,D)) for w in wanted):
                            reasons["dimension incompatible"]+=1; continue
                        anycell=True
                        k=(len(ps),len(ts))
                        survivors[k]+=1
                        if all(lo==hi for lo,hi in D): exact[k]+=1
                        cell=(a,b,c,um,pat,D)
                        digest.update((repr(cell)+"\n").encode())
                        examples.setdefault(k,cell)
                    if anycell: na+=1; active=True
                ns+=active
    print("rank-seven proper Horn rows",len(horn(7)))
    print("excluded gap-refined cells",sorted(reasons.items()))
    print("remaining supports / tie assignments / refined cells",ns,na,sum(survivors.values()))
    print("survivors by (classes,ties)",sorted(survivors.items()))
    print("survivors with all dimensions exact",sorted(exact.items()))
    print("examples (parent gap masks, unit-gap mask, parent omission triples, dimension intervals)",
          sorted(examples.items()))
    print("survivor transcript sha256",digest.hexdigest())
main()
```
