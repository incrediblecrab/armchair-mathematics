```python
from itertools import product
from collections import Counter

def sat(a):
    return 15 if a.bit_count() >= 3 else a

S = [(u,r,a,b) for u,r in product(range(4), repeat=2)
     for a in range(16) if sat(a)==a and a>>r&1
     for b in range(16) if sat(b)==b and b>>u&1]
ix = {s:i for i,s in enumerate(S)}
n = len(S)

# One arc is traversed from p to q. Its word ends with a real core edge.
# Color 2 is supplied by its hub when each core vertex retires.
def transitions(core):
    out=[]
    for u,r,a,b in S:
        nbr=[]
        for t in range(4):
            if core and sat(a|4|1<<t)==15:
                nbr.append(ix[t,r,(1<<u)|(1<<r),sat(b|1<<t)])
            if not core and sat(b|1<<t)==15:
                nbr.append(ix[u,t,sat(a|1<<t),(1<<r)|(1<<u)])
        out.append(nbr)
    return out

C,R = transitions(True),transitions(False)
def pre(F,T):
    out=[]
    for ns in F:
        v=0
        for j in ns:
            v|=T[j]
        out.append(v)
    return tuple(out)

def mask(js):
    z=0
    for j in js:z|=1<<j
    return z

# Demand at q is deferred to the next arc. Discarding earned supplies
# is allowed; it can only strengthen later retirement requirements.
D=tuple(mask(j for j,(v,t,c,d) in enumerate(S)
             if u==v==1 and r==t and not(c&~a or d&~b))
        for u,r,a,b in S)
toprow=mask(i for i,s in enumerate(S) if s[0]==1)
TOP=(toprow,)*n
def meet(A,B):return tuple(x&y for x,y in zip(A,B))

def common(L,K):
    keys=list(product(range(1,L+1),range(K+1)))
    M=dict.fromkeys(keys,TOP)
    M[1,0]=pre(C,D)
    rounds=0
    while True:
        Q=dict(M)
        for (c,k),T in M.items():
            for z,H in [((min(L,c+1),k),C),((c,min(K,k+1)),R)]:
                Q[z]=meet(Q[z],pre(H,T))
        rounds+=1
        if M==Q:return M,rounds
        M=Q

def perm(p):
    pm=[sum(1<<p[j] for j in range(4) if m>>j&1) for m in range(16)]
    return [ix[p[u],p[r],pm[a],pm[b]] for u,r,a,b in S]

def reindex_bits(b,P):
    v=0
    while b:
        h=b&-b
        v|=1<<P[h.bit_length()-1]
        b-=h
    return v

def pairs(M,other):
    # p=0,q=1, x=2. y=2 and y=3 are both considered, so xy
    # supplies the third color at each hub together with p and q.
    # The other hub is also a real neighbor of the start vertex.
    P=perm((1,0,2,3) if other==2 else (1,0,3,2))
    ans={}
    for key,T in M.items():
        A=[0]*n
        B=[0]*n
        for i,(u,r,a,b) in enumerate(S):
            if u!=0:continue
            val=T[ix[u,r,sat(a|1<<other),b]]
            A[i]=val
            B[P[i]]=reindex_bits(val,P)
        ans[key]=(A,B)
    return ans

L,K=6,5
M,rounds=common(L,K)
keys=[t for t in M if t[0]>=2]
print("coarse universal arc relations: rounds",rounds,"buckets",len(keys),
      "last bucket in each coordinate is unbounded")
A,B=pairs(M,2),pairs(M,3)
stats=Counter()
bad=[]
minnon=[10**9,10**9]
for k,l in product(keys,repeat=2):
    if k[1]+l[1]<4:continue
    nums=[]
    for mode,P in enumerate((A,B)):
        F,H=P[k][0],P[l][1]
        total=0
        for i,row in enumerate(F):
            while row:
                h=row&-row
                total+=(H[h.bit_length()-1]>>i)&1
                row-=h
        nums.append(total)
        if total:minnon[mode]=min(minnon[mode],total)
    stats[tuple(bool(z) for z in nums)]+=1
    if not any(nums):bad.append((k,l))
print("root bucket pairs (equal hubs close, distinct hubs close):",dict(stats),
      "smallest positive labeled state-pair counts",minnon)
print("first unresolved coarse checks:",bad[:12])
print("distinct-hub common entry counts, rows=core length 2..6+, cols=rim progress 0..5+:")
for c in range(2,L+1):
    print([sum(v.bit_count() for v in B[c,j][0]) for j in range(K+1)])
```
