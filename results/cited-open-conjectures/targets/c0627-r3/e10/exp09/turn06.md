```python
import itertools, math, time
from collections import Counter
import numpy as np

# Ignore the absolute vertical labels. A fibre used exactly once permits a
# switch by delta_x in C4^2. Certify the vertical K=C4^2 in each middle
# layer, uniformly over every lift of the differences' parity colours.
start = time.monotonic()
def add(a,b):
    return a ^ b ^ (((a & b) & 0x55) << 1)
def neg(a):
    return a ^ ((a & 0x55) << 1)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def subsets(m,n):
    if n==0:
        yield 0
    elif n==m.bit_count():
        yield m
    else:
        for t in itertools.combinations(bits(m),n):
            yield sum(1<<j for j in t)
def prodset(s,t):
    return frozenset(add(x,y) for x in s for y in t)
# Each nonzero parity has two primitive cyclic lines; changing the sign
# of a generator only translates its switch sumset.
options=[]
for p in (1,4,5):
    u,v=[a for a in range(16) if a&5==p and a<neg(a)]
    L=[]
    for n in range(17):
        poss=set()
        for i in range(n+1):
            s=frozenset([0])
            for w in [u]*min(3,i)+[v]*min(3,n-i):
                s=prodset(s,(0,w))
            poss.add(s)
        L.append(poss)
    options.append(L)
rob={}
minimal=[]
for n in range(17):
    for i in range(n+1):
        for j in range(n-i+1):
            t=(i,j,n-i-j)
            implied=any(all(a>=b for a,b in zip(t,u)) for u in minimal)
            robust=implied or all(len(prodset(prodset(s,v),w))==16
                         for s,v,w in itertools.product(*(L[k] for L,k in zip(options,t))))
            rob[t]=robust
            if robust and not implied: minimal.append(t)
print("minimal uniform switch triples up to colour permutations",
      sorted(set(tuple(sorted(t,reverse=True)) for t in minimal)),flush=True)

ALL=65535
X=[sum(((x>>i)&1)<<(2*i) for i in range(4)) for x in range(16)]
H=[0]*65536
for m in range(1,65536):
    b=m&-m
    H[m]=add(H[m-b],X[b.bit_length()-1])
eligible=[[],[]]
for m,h in enumerate(H):
    n=m.bit_count()
    if h&85 or n<min(map(sum,minimal)): continue
    target=sum(((h>>(2*i+1))&1)<<i for i in range(4))
    for ix,k in enumerate((8,12)):
        if n>k or (k-n)%2: continue
        d=(k-n)//2
        for T in itertools.combinations(bits(ALL^m),d):
            v=0
            for x in T: v^=x
            if v==target:
                eligible[ix].append(m); break
def maximal(ms):
    keep=[]
    for m in sorted(ms,key=int.bit_count,reverse=True):
        if not any((m&g)==m for g in keep): keep.append(m)
    return keep
eligible=list(map(maximal,eligible))
masks=sorted(set(eligible[0]+eligible[1]))
pos={m:i for i,m in enumerate(masks)}
testbits=[sum(1<<pos[m] for m in row) for row in eligible]
print("maximal horizontally zero singleton masks for 8,12",list(map(len,eligible)),flush=True)
# For 16 we may select exactly one term from EVERY fibre, horizontally
# zero. Thus full switches at 8 or 12 already suffice at 16.
maxreq=max(max(t) for t in minimal)
M=np.array(masks,dtype=np.uint16)
pop=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
ge=[[] for _ in range(maxreq+1)]
ge[0]=[(1<<len(M))-1]*65536
for off in range(0,65536,256):
    ranks=pop[np.arange(off,off+256,dtype=np.uint16)[:,None]&M]
    for j in range(1,maxreq+1):
        ge[j].extend(int.from_bytes(row,"little")
                     for row in np.packbits(ranks>=j,axis=1,bitorder="little"))
pats={t:[u for u in minimal if all(a>=b for a,b in zip(t,u))]
      for t in rob if rob[t]}
def check(A,B,C,ts):
    h8,h12=testbits
    for i,j,k in ts:
        s=ge[i][A]&ge[j][B]&ge[k][C]
        if h8&s: h8=0
        if h12&s: h12=0
        if not h8|h12: return "vertical kernel"
    return "only 8" if not h8 else "only 12" if not h12 else "neither"

# Exact parity-colour tables. Reflections and coordinate permutations
# preserve horizontal zero sums of these lengths. The total vertical
# sum requires XOR of all differences to be zero.
perms=[[t^sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)]
       for pi in itertools.permutations(range(4)) for t in range(16)]
tabs=[([sum(1<<p[j] for j in bits(m)) for m in range(256)],
       [sum(1<<p[j+8] for j in bits(m)) for m in range(256)]) for p in perms]
def reps(mask,n,group):
    rest=set(subsets(mask,n))
    while rest:
        a=rest.pop(); l,h=a&255,a>>8
        orb={t[l]|u[h] for t,u in group}
        rest.difference_update(orb)
        yield a,len(orb),[(t,u) for t,u in group if t[l]|u[h]==a]
for nz in range(17):
    stats=Counter(); badspread=Counter(); first=None
    for Z,w,G in reps(ALL,nz,tabs):
        r=16-nz
        for a in range((r+2)//3,r+1):
            if a%2!=r%2: continue
            bs=[b for b in range((r-a+1)//2,min(a,r-a)+1) if b%2==a%2]
            if not bs: continue
            for A,wa,GA in reps(ALL^Z,a,G):
                avail=ALL^(Z|A)
                for b in bs:
                    c=r-a-b
                    mult=6//math.prod(math.factorial(k) for k in Counter((a,b,c)).values())
                    ts=pats.get((a,b,c))
                    if not ts:
                        stats["switches not uniformly full even on all sites"]+=w*wa*mult*math.comb(r-a,b)
                        continue
                    for B in subsets(avail,b):
                        C=avail^B
                        kind=check(A,B,C,ts)
                        stats[kind]+=w*wa*mult
                        if kind!="vertical kernel":
                            badspread[(a,b,c)]+=w*wa*mult
                            if first is None: first=(A,B,C,kind)
    expected=math.comb(16,nz)*(3**(16-nz)+3*(-1)**(16-nz))//4
    assert sum(stats.values())==expected,(nz,stats,expected)
    print("matched",nz,"labelled",dict(stats),
          "globally robust but not certified: colour profiles",dict(sorted(badspread.items())),
          "first masks",first,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>160: break
```
