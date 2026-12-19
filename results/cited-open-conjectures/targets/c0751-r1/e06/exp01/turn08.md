```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
from time import monotonic

def A(k):
    return {y:t for y,t in [
        (-1,[3*i-1 for i in range(-k,k+2)]),
        (0,[2*i-1 for i in range(-3*k-2,3*k+4) if i!=1]),
        (1,[3*i+1 for i in range(-k-1,k+1)]),(2,[-1])]}

X,Z=A(1),A(5)
G={y:[(x,z) for x in X[y] for z in Z[y]] for y in X}
def pgcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
def div(a,b):
    q=0
    while a:
        d=a.bit_length()-b.bit_length()
        assert d>=0
        q|=1<<d; a^=b<<d
    return q
def catalog(c):
    H={y:sorted({x+c*z for x,z in G[y]}) for y in G}
    B,M=H[-1],H[0]
    assert H[1]==sorted(-h for h in B)
    req=[sum(1<<B.index(x+c*z) for x,z in G[-1] if (x,z)[j]==v)
         for j in (0,1) for v in sorted({p[j] for p in G[-1]})]
    groups=defaultdict(list); pos={}; neg={}
    bit=lambda h:1<<(150+h)
    mid=sum(map(bit,M))
    for u in range(1,1<<len(B)):
        if not all(u&r for r in req): continue
        ev=sum(((u>>(2*i))&1)<<i for i in range((len(B)+1)//2))
        od=sum(((u>>(2*i+1))&1)<<i for i in range(len(B)//2))
        d=pgcd(ev,od)
        groups[div(ev,d),div(od,d)].append(u)
        pos[u]=sum(bit(h) for i,h in enumerate(B) if u>>i&1)
        neg[u]=sum(bit(-h) for i,h in enumerate(B) if u>>i&1)
    bs=sorted({(h-k)//(Y-y) for y,Y in combinations(sorted(H),2)
               for h in H[y] for k in H[Y] if (h-k)%(Y-y)==0},
              key=lambda b:(-abs(b),b))
    ts=[bit(H[2][0]+2*b) for b in bs]
    def insert(rows,e):
        while e>1:
            j=e.bit_length()-1
            if not rows[j]: rows[j]=e; return True
            e^=rows[j]
        return not e
    record={}
    for vs in groups.values():
        for u in vs:
            ls=[pos[u]>>b if b>=0 else pos[u]<<-b for b in bs]
            for v in vs:
                rows=[0]*210
                insert(rows,mid|((1+u.bit_count()+v.bit_count())&1))
                for b,T,L in zip(bs,ts,ls):
                    R=neg[v]<<b if b>=0 else neg[v]>>-b
                    O=L|R
                    loss=((L&R).bit_count()+bool(O&T))&1
                    if not insert(rows,((O|T)&mid)|loss): break
                else:
                    # Back-substitute into every affine middle solution.
                    sols=[1]
                    for i,h in enumerate(M):
                        p=bit(h); eq=rows[p.bit_length()-1]
                        if eq:
                            sols=[s|(p if (s&eq).bit_count()%2 else 0) for s in sols]
                        else:
                            sols+= [s|p for s in sols]
                    record[u,v]=[sum(1<<i for i,h in enumerate(M) if bit(h)&s) for s in sols]
    return B,M,record

clock=monotonic()
BL,ML,L=catalog(-1)
BR,MR,R=catalog(1)
print("catalog sizes",[(len(t),sum(map(len,t.values())),sum(u!=v for u,v in t))
                      for t in (L,R)],flush=True)

def cell_data(grid,lh,rh,left,right):
    return [(x,z,left.index(lh(x,z)),right.index(rh(x,z))) for x,z in grid]

def covers(grid,l,r):
    C=[(x,z,i,j) for x,z,i,j in grid if l>>i&1 and r>>j&1]
    if (len({x for x,z,i,j in C})!=len({x for x,z,i,j in grid}) or
        len({z for x,z,i,j in C})!=len({z for x,z,i,j in grid}) or
        len({i for x,z,i,j in C})!=l.bit_count() or
        len({j for x,z,i,j in C})!=r.bit_count()): return 0
    return len(C)

O=cell_data(G[-1],lambda x,z:x-z,lambda x,z:x+z,BL,BR)
compatible=defaultdict(list)
widths=Counter()
for uv in L:
    for ab in R:
        s=covers(O,uv[0],ab[0]); t=covers(O,uv[1],ab[1])
        if s and t:
            compatible[uv].append(ab); widths[s,t]+=1
print("joint outer-mask pairs",sum(widths.values()),"maximal cell counts for each layer",
      sorted(widths.items()),flush=True)

C=cell_data(G[0],lambda x,z:x-z,lambda x,z:x+z,ML,MR)
RR=[(ab,r) for ab,rs in R.items() for r in rs]
by_group=defaultdict(int)
right_bit=[0]*len(MR)
for k,(ab,r) in enumerate(RR):
    by_group[ab]|=1<<k
    while r:
        p=r&-r; right_bit[p.bit_length()-1]|=1<<k; r^=p
ALL=(1<<len(RR))-1
@lru_cache(maxsize=16384)
def has_any(bits):
    out=0
    while bits:
        p=bits&-bits; bits^=p; out|=right_bit[p.bit_length()-1]
    return out
# For each left mask, intersect bitsets indexing the right masks. A pair
# is realizable iff its maximal common middle grid covers both axis
# shadows and every occupied level of both diagonal pencils.
xid={x:i for i,x in enumerate(X[0])}; zid={z:i for i,z in enumerate(Z[0])}
rows=[[] for _ in ML]
for x,z,i,j in C: rows[i].append((xid[x],zid[z],1<<j))
joint=left_used=0; group_joint=Counter(); sample=None
for uv,ls in L.items():
    permitted=sum(by_group[ab] for ab in compatible[uv])
    if not permitted: continue
    for l in ls:
        xr=[0]*len(xid); zr=[0]*len(zid); lr=[]; allowed=0
        for i,row in enumerate(rows):
            if not l>>i&1: continue
            q=0
            for x,z,b in row: xr[x]|=b; zr[z]|=b; q|=b
            lr.append(q); allowed|=q
        hit=permitted & (ALL ^ has_any(((1<<len(MR))-1)^allowed))
        for q in zr+xr+lr:
            hit&=has_any(q)
            if not hit: break
        if hit:
            n=hit.bit_count(); joint+=n; left_used+=1; group_joint[uv]+=n
            if sample is None:
                ab,r=RR[(hit&-hit).bit_length()-1]
                sample=(hex(uv[0]),hex(uv[1]),hex(l),hex(ab[0]),hex(ab[1]),hex(r))
print("realizable joint catalogs",joint,"left middle masks used",left_used,
      "left outer groups used",len(group_joint),"example (u,v,middle) each pencil",sample,
      "seconds",round(monotonic()-clock,2),flush=True)
```
