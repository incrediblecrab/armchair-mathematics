```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd
from time import monotonic

# Follow the first (1,2) failure, at rank 37 and thresholds (20,21).
# The closure sizes are 39 > 18 > 15: the last flat consists of Q-loops.
# In the loopless core the marked rank-two flat is a three-point circuit.
r, L = 37, 15
d = (r-1)//2
start = monotonic()
width = (factorial(2*r+4) << (5*r+32)).bit_length()
B = 1 << width
def pack(v):
    return sum(c << (width*i) for i,c in enumerate(v))
def unpack(v,n):
    out=[]
    for _ in range(n):
        c=v % B
        if c>B//2:
            c-=B
        out.append(c)
        v=(v-c)//B
    assert v==0
    return tuple(out)

# A coefficient in a binomial column counts signed partial chains on at
# most 2r+2 elements. Each partial chain refines to a maximal one, each
# maximal one can be encoded by a permutation, and each chain's total
# absolute kernel/flag weight is <= 2^r. The packing bound is conservative.
K = [pack([(-1)**(g+1)]*(g+1)) for g in range(r+1)]
VK = [pack([(-1)**(g+1)]*g) for g in range(r+1)]
W = [pack([(-1)**(g-i)*comb(g+1-i,i) for i in range((g+1)//2+1)])
     for g in range(r)]
last = [1]+[-W[g-1] for g in range(1,r)]

ids, ranks, children = {}, [], []
def intern(rank,ch):
    key=rank,tuple(sorted(ch.items()))
    if key not in ids:
        ids[key]=len(ranks)
        ranks.append(rank)
        children.append(key[1])
    return ids[key]

def core(weights,lines):
    # Lines of size two omitted from the input are filled in automatically.
    n=sum(weights)
    k=len(weights)
    E=(1<<k)-1
    lines={sum(1<<i for i in line) for line in lines}
    for i,j in combinations(range(k),2):
        a=(1<<i)|(1<<j)
        if not any(a&b==a for b in lines):
            lines.add(a)
    for i,j in combinations(range(k),2):
        a=(1<<i)|(1<<j)
        assert sum(a&b==a for b in lines)==1
    flats=[0]+[1<<i for i in range(k)]+sorted(lines)+[E]
    rk={f:(0 if not f else 3 if f==E else 1 if f.bit_count()==1 else 2) for f in flats}
    sz={f:sum(v for i,v in enumerate(weights) if f>>i&1) for f in flats}
    assert max(sz[f] for f in lines)<=n-2
    upper={f:[g for g in flats if f&g==f] for f in flats}
    span,between={},{}
    for f in flats:
        for g in upper[f]:
            mids=[j for j in upper[f] if j&g==j and j!=g]
            between[f,g]=mids+[g]
            a=[comb(sz[g]-sz[f],i) for i in range(sz[g]-sz[f]+1)]
            for j in mids:
                for i,v in enumerate(span[f,j]):
                    a[i]-=v
            span[f,g]=a
    types={}
    for f in reversed(flats):
        count=Counter()
        for g in upper[f]:
            if f==g:
                continue
            delta=sz[g]-sz[f]
            cyc=[0]*(delta+1)
            # Inclusion-exclusion over marked coloops of a spanning subset.
            # Unmarked elements span j, marked elements form a basis modulo j.
            for j in between[f,g]:
                b=rk[g]-rk[j]
                u=(-1)**b*span[j,g][b]
                for i,v in enumerate(span[f,j]):
                    cyc[b+i]+=u*v
            assert min(cyc)>=0
            for i,v in enumerate(cyc):
                if v:
                    assert i>rk[g]-rk[f]
                    count[types[g],delta-i]+=v
        types[f]=intern(n-sz[f]-(3-rk[f]),count)
    return types[0]

@cache
def data(a,j):
    k=ranks[a]+j
    if not k:
        return 1,1
    fs,gs=[0]*(k+1),[0]*(k+1)
    for (b,extra),mult in (*children[a],((a,0),1)):
        for i in range(j+1):
            gap=k-ranks[b]-extra-i
            if gap==0:
                continue
            F,G=data(b,extra+i)
            w=mult*comb(j,i)
            fs[gap]+=w*F
            gs[gap]+=w*G
    return (sum(fs[g]*K[g] for g in range(1,k+1)),
            sum(gs[g]*W[g-1] for g in range(1,k+1)))

def columns(a):
    cols=[]
    for j in range(r):
        hp,gp=0,0
        for (b,extra),mult in (*children[a],((a,0),1)):
            gap=r-ranks[b]-extra-j
            if gap<=0:
                continue
            F,G=data(b,extra+j)
            hp+=F*(mult*VK[gap])
            gp+=G*(mult*last[gap-1])
        H=unpack(hp,r)
        C=unpack(gp,d+1)
        assert H==tuple(sum(C[i]*comb(r-1-2*i,k-i) for i in range(d+1)
                            if i<=k<=r-1-i) for k in range(r))
        cols.append(C)
    return cols

def ev(g,a,k):
    y,sh=g[-1],k
    for v in g[-2::-1]:
        y=y*a+(v<<sh)
        sh+=k
    return y

def separators():
    n=r-2
    A,f=[1],[1]+[0]*n
    for j in range(1,n+1):
        A=[((k+1)*A[k] if k<len(A) else 0)+((j-k)*A[k-1] if k else 0)
           for k in range(j)]
        for k,v in enumerate(A):
            f[k+1]+=comb(n,j)*v
    G=[]
    for i in range(n//2+1):
        G.append(f[i]-sum(v*comb(n-2*j,i-j) for j,v in enumerate(G)))
    g=[(-1)**i*v for i,v in enumerate(G)]
    iv=[]
    for e in range(-r-3,r+4):
        k=max(0,5-e)
        step=1<<max(0,e-5)
        a=32*step
        v=ev(g,a,k)
        for _ in range(32):
            b=a+step
            w=ev(g,b,k)
            if not v:
                iv.append((a,a,k,0))
            elif w and (v>0)!=(w>0):
                iv.append((a,b,k,v>0))
            a,v=b,w
    assert len(iv)==len(g)-1
    out=[]
    for j,(a,b,k,positive) in enumerate(iv[:d-1],1):
        for _ in range(130):
            if a==b:
                break
            c=a+b
            k+=1
            v=ev(g,c,k)
            if not v:
                a=b=c
            elif (v>0)==positive:
                a,b=c,2*b
            else:
                a,b=2*a,c
        out.append(tuple(((-1)**(j+i)*(a if (j+i)%2==0 else b)**i
                          << (k*(d-i)),
                          (-1)**(j+i)*(b if (j+i)%2==0 else a)**i
                          << (k*(d-i))) for i in range(d+1)))
    return out

S=separators()
def certified(c,strict):
    threshold=int(strict)
    return (min(c[0],c[-1])>=threshold and
            all(sum(v*(lo if v>=0 else hi) for v,(lo,hi) in zip(c,row))>=threshold
                for row in S))

def sturm(c):
    def prim(v):
        while v and v[-1]==0:
            v.pop()
        if not v:
            return []
        t=gcd(*v)
        return [w//t for w in v]
    def rem(a,b):
        a=a[:]
        while a and len(a)>=len(b):
            k=len(a)-len(b)
            u,v=abs(b[-1]),a[-1]*(1 if b[-1]>0 else -1)
            a=[w*u for w in a]
            for i,w in enumerate(b):
                a[i+k]-=v*w
            a=prim(a)
        return [-v for v in a]
    a=prim(list(c))
    b=prim([i*v for i,v in enumerate(a) if i])
    seq=[a]
    while b:
        seq.append(b)
        a,b=b,rem(a,b)
    def changes(v):
        w=[x>0 for x in v if x]
        return sum(a!=b for a,b in zip(w,w[1:]))
    return (changes([p[-1]*(-1)**(len(p)-1) for p in seq])-changes([p[0] for p in seq]),
            len(seq[0])-len(seq[-1]))

def test(name,weights,lines,witness=False):
    a=core(weights,lines)
    cols=columns(a)
    def shifted(m,j):
        return tuple(sum(comb(m+L,k-j)*cols[k][i] for k in range(j,r))
                     for i in range(d+1))
    for m in range(1,33):
        if all(certified(shifted(m,j),j==0) for j in range(r)):
            print(name,"all m >=",m,"certified",flush=True)
            break
        c=shifted(m,0)
        if not certified(c,True):
            print("actual separator miss",name,m,c,"Sturm/sqf",sturm(c),flush=True)
    else:
        print("unresolved m>=33",name,flush=True)
    if witness:
        c=shifted(1,0)
        print("m=1 Gamma endpoints",c[0],c[-1],"Sturm/sqf",sturm(c),flush=True)

for off in ((21,),(20,1),(11,10),(7,7,7),(6,5,4,3,2,1),(3,)*7,(2,)*10+(1,),(1,)*21):
    test(("rational marked line",off),(1,1,1)+off,[(0,1,2)],off==(1,)*21)

fano=[(i-1,j-1,(i^j)-1) for i in range(1,8) for j in range(i+1,8) if (i^j)>j]
for off in ((6,5,5,5),(15,3,2,1),(18,1,1,1)):
    test(("binary Fano",off),(1,1,1)+off,fano)
print("distinct restriction types",len(ids),"seconds",round(monotonic()-start,1))
```
