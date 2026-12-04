```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

E = [p for p in combinations(range(6),2) if p[0]//2 != p[1]//2]
v,x,y = 12,13,14
core = 4095
def bits(b):
    while b:
        t=b&-b
        yield t.bit_length()-1
        b^=t

def base(xy):
    a=[sum(1<<j for j,f in enumerate(E) if set(e).isdisjoint(f)) for e in E]+[0]*3
    for i,j in [(v,x),(v,y)]+([(x,y)] if xy else [])+[(i,j) for i in range(12) if 0 in E[i] for j in (x,y)]:
        a[i]|=1<<j; a[j]|=1<<i
    return a

pat={4:defaultdict(set),5:defaultdict(set)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    for k in (4,5):
        h=(1<<k)-1
        key=tuple(m&h for m in a[:k])
        val=tuple(m&h for m in a[k:])+(((a[4]>>5)&1,) if k==4 else ())
        pat[k][key].add(val)

def rules(a,k,last=False):
    for sub in combinations(range(len(a)),k):
        if last and sub[-1]!=len(a)-1: continue
        key=tuple(sum(((a[i]>>j)&1)<<z for z,j in enumerate(sub)) for i in sub)
        if key in pat[k]: yield sub,pat[k][key]

def pairfilter(a,L,ok,last):
    cols=[sum(1<<j for j,m in enumerate(L) if m>>i&1) for i in range(len(a))]
    for sub,rs in rules(a,4,last):
        gs=[(1<<len(L))-1]
        for k in sub:
            h=cols[k]; gs=[b&~h for b in gs]+[b&h for b in gs]
        bad={}
        for p,q,e in rs:
            if gs[p] and gs[q]: bad[p,e]=bad.get((p,e),0)|gs[q]
        for (p,e),b in bad.items():
            row=ok[e]; b=~b
            for i in bits(gs[p]): row[i]&=b
    return ok

def initial(xy):
    a=base(xy)
    L=[m|(k<<x) for k in range(4) for m in range(4096)]
    for sub,rs in rules(a,5):
        h=sum(1<<i for i in sub)
        bad={sum(1<<sub[i] for i in bits(m)) for m, in rs}
        L=[m for m in L if m&h not in bad]
    return a,L,pairfilter(a,L,[[(1<<len(L))-1]*len(L) for _ in range(2)],False)

def name(a,L,ok,r):
    n=len(a)
    A=[m|(((L[r]>>i)&1)<<n) for i,m in enumerate(a)]+[L[r]]
    P=[(i,e) for e in (0,1) for i in bits(ok[e][r])]
    T=[L[i]|(e<<n) for i,e in P]
    expansion=[0]*len(L)
    for j,(i,e) in enumerate(P): expansion[i]|=1<<j
    tab=[]
    for start in range(0,len(L),8):
        col=[0]*256
        for b in range(1,256):
            lo=b&-b; i=start+lo.bit_length()-1
            col[b]=col[b^lo] | (expansion[i] if i<len(L) else 0)
        tab.append(col)
    @lru_cache(None)
    def expand(b):
        z=0
        for col in tab:
            z|=col[b&255]; b>>=8
            if not b: break
        return z
    O=[[expand(ok[e][i]) for i,_ in P] for e in (0,1)]
    return A,T,pairfilter(A,T,O,True)

def game(a,L,ok,target=None):
    n=len(a); allnamed=(1<<n)-1; active=(1<<(n+len(L)))-1
    named=[m|(1<<i)|sum(1<<(n+j) for j,t in enumerate(L) if t>>i&1) for i,m in enumerate(a)]
    rob=named+[m|((ok[1][j]|(1<<j))<<n) for j,m in enumerate(L)]
    C=list(combinations_with_replacement(range(n),3)); ix={p:i for i,p in enumerate(C)}
    nbr=[list(bits(m&allnamed)) for m in named]
    idx3=[[[ix[tuple(sorted((i,j,k)))] for k in range(n)] for j in range(n)] for i in range(n)]
    dest=[list({idx3[i][j][k] for i in nbr[c] for j in nbr[d] for k in nbr[f]}) for c,d,f in C]
    W=[active&~(named[i]|named[j]|named[k]) for i,j,k in C]
    root=ix[v,x,x]; hist=[]
    while True:
        b=W[root]; hist.append((b&allnamed).bit_count()+(b>>n).bit_count())
        if target is not None and not b&(1<<target): return b,hist
        pre={}
        for z in set(W):
            p=0
            for j in bits(z): p|=rob[j]
            pre[z]=p
        front=[pre[w] for w in W]
        Z=[]
        for w,ds in zip(W,dest):
            if w:
                for d in ds:
                    w&=front[d]
                    if not w: break
            Z.append(w)
        if Z==W: return b,hist
        W=Z

# Fix the star center 0. The remaining graph symmetries swap the last
# two parts and independently reverse them. Do not exchange x and y.
perms=[]
for tail in ((1,2),(2,1)):
    for f,g in product(range(2),repeat=2):
        q=[0,1,2*tail[0]+f,2*tail[0]+1-f,2*tail[1]+g,2*tail[1]+1-g]
        perms.append([E.index(tuple(sorted((q[i],q[j])))) for i,j in E])
def rep(m):
    return min((m&~core)|sum(1<<p[i] for i in bits(m&core)) for p in perms)

for xy in (0,1):
    start=monotonic()
    a,L,ok=initial(xy)
    row,h=game(a,L,ok)
    B=[L[i] for i in bits(row>>15)]
    assert not row&32767
    groups=Counter(map(rep,B))
    assert set(groups)<=set(B)
    print("xy, initial root history, naming orbits, types:",xy,h,len(groups),len(B),flush=True)
    stats=Counter(); survivors=[]; examples={}
    for m,wt in sorted(groups.items()):
        A,T,O=name(a,L,ok,L.index(m))
        b,hh=game(A,T,O,target=15)
        survives=bool(b&(1<<15))
        tag=("Y" if (m>>y)&1 else "N", "fixed" if survives else len(hh)-1)
        stats[tag]+=wt
        examples.setdefault(str(tag),(m,wt,len(T),hh))
        if survives: survivors.append((m,wt))
    print("xy, root fate by role (weighted), survivors (mask,orbit), examples, seconds:",
          xy,dict(stats),survivors,examples,round(monotonic()-start,2),flush=True)
```
