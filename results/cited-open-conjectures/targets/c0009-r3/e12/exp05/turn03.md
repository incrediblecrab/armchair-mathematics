```python
from itertools import product, combinations
from functools import cache, lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter
import numpy as np

# General staggered model: any four-rank words; at boundary h, x->y is
# red for x>y, or x=y in mask[h]. Require OR(mask[h]) == 15.
# This contains the short-packet model (use mask 15 after the short packet).
# At target 4b-2 every nonempty packet has length 2, 3 or 4.
W = [w for k in (2,3,4) for w in product(range(4), repeat=k)]
n = len(W)
L = list(map(len,W))
cost = [4-k for k in L]
idx = {w:i for i,w in enumerate(W)}
rev = [idx[w[::-1]] for w in W]
I = {k:np.array([i for i in range(n) if L[i] == k]) for k in (2,3,4)}
orders = ((0,4,1,3,2),(4,0,3,1,2))
subs = [[q for q in range(16) if (q&m)==q] for m in range(16)]
present = [reduce(or_,(1<<x for x in w)) for w in W]

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def ones(x):
    while x:
        z=x&-x
        yield z.bit_length()-1
        x^=z

@cache
def terms(lengths, interior):
    blocks = [(h,i) for h,k in enumerate(lengths) for i in range(k)]
    T = set()
    for s in combinations(blocks,5):
        if len({h for h,i in s}) != len(lengths):
            continue
        for o in orders:
            m=0
            for u,v in zip(o,o[1:]):
                (h,i),(g,j) = s[u],s[v]
                if h==g:
                    continue
                if (g,h)==interior or (len(lengths)==3 and (g,h)==(2,0)):
                    h,i,g,j=g,j,h,i
                if (h,g)==interior:
                    m |= 1<<(4*i+j)
                elif len(lengths)==3 and (h,g)==(2,0):
                    m |= 1<<(16+4*i+j)
                else:
                    break
            else:
                T.add(m)
    minimal=[]
    for m in sorted(T,key=int.bit_count):
        if not any((t&m)==t for t in minimal):
            minimal.append(m)
    return tuple(minimal)

X=np.full((n,4),-1,dtype=int)
for i,w in enumerate(W):
    X[i,:len(w)]=w
sig=[]; A=[]; closing=[]; grouped=[]; pred=[]
for a in range(16):
    M=np.zeros((n,n),dtype=np.uint16)
    for i,j in product(range(4),repeat=2):
        x,y=X[:,i,None],X[None,:,j]
        e=(x>=0)&(y>=0)&((x>y)|((x==y)&(((a>>np.maximum(x,0))&1)!=0)))
        M |= e.astype(np.uint16)<<(4*i+j)
    sig.append(M)
    good=np.ones((n,n),dtype=bool)
    for k,l in product(I,repeat=2):
        ix=np.ix_(I[k],I[l])
        sub=M[ix]
        z=np.ones(sub.shape,dtype=bool)
        for mask in terms((k,l),(0,1)):
            z &= (sub&mask)!=mask
        good[ix]=z
    A.append(good)
    closing.append([bits(row) for row in good[np.ix_(rev,rev)]])
    pred.append([tuple(map(int,np.flatnonzero(row))) for row in good.T])
    g=defaultdict(list)
    for v,P in enumerate(pred[-1]):
        if P:
            g[cost[v],P].append(v)
    grouped.append(tuple((k,P,V) for (k,P),V in g.items()))

def blank():
    return [[[0]*n for z in range(16)] for d in range(3)]

# R_m[d][z][v]: bitset of starts of m-block chains ending at v, total
# deficit d, every bit of z assigned to a boundary as a red equality.
R=blank()
for v in range(n):
    R[cost[v]][0][v]=1<<v
hist=[None,R]

def step(R):
    S=blank()
    for z in range(16):
        for a in subs[z]:
            before=z^a
            for k,P,V in grouped[a]:
                for d in range(k,3):
                    val=reduce(or_,map(R[d-k][before].__getitem__,P),0)
                    if val:
                        row=S[d][z]
                        for v in V:
                            row[v] |= val
    return S

stable=None
for m in range(2,19):
    T=step(hist[-1])
    hist.append(T)
    print("m, reachable endpoint pairs for d=2, all equalities assigned:",
          m,sum(x.bit_count() for x in T[2][15]),flush=True)
    if T==hist[-2]:
        stable=m-1
        print("EXACT FIXED POINT: all 48 bitset relations constant from m =",stable,flush=True)
        break

def H(m):
    return hist[min(m,stable) if stable else m]

@cache
def groups(m,d,z):
    g=defaultdict(int)
    for v,starts in enumerate(H(m)[d][z]):
        if starts:
            g[starts] |= 1<<v
    return tuple(g.items())

@cache
def inner_filter(side,a,fixed,lf,lt):
    # Return the two-block-safe words and the extra exclusions triggered by
    # specific closing edges on F,S,T (side 0) or F,U,T (side 1).
    ok=bits(A[a][fixed,:] if side==0 else A[a][:,fixed])
    bad=defaultdict(int)
    for k in I:
        sub=sig[a][fixed,I[k]] if side==0 else sig[a][I[k],fixed]
        for m in terms((lf,k,lt),(side,side+1)):
            h,e=m>>16,m&65535
            bad[h] |= sum(1<<int(i) for i in I[k][(sub&e)==e])
    return ok,tuple(bad.items())

@lru_cache(maxsize=120000)
def allowed(side,a,fixed,lf,lt,closing_edges):
    ok,excl=inner_filter(side,a,fixed,lf,lt)
    for h,bad in excl:
        if (closing_edges&h)==h:
            ok &= ~bad
    return ok

def test(b):
    B,M=H(b),b-2
    stats=Counter()
    for c in range(16):
        z=15^c
        for t,fs in enumerate(B[2][z]):
            for f in ones(fs & closing[c][t]):
                # Missing ranks can always be assigned at the closing boundary.
                if z & ~(present[t]&present[f]):
                    continue
                stats["pair-qualified"]+=1
                e=int(sig[c][t,f])
                h,k=L[f],L[t]
                rem=2-cost[f]-cost[t]
                assert rem>=0
                S0=allowed(0,0,f,h,k,e)
                U0=allowed(1,0,t,h,k,e)
                if not S0 or not U0:
                    continue
                if not any((ss&S0) and (uu&U0) for ss,uu in groups(M,rem,0)):
                    continue
                stats["end-window-qualified-before-mask-allocation"]+=1
                for a in subs[z]:
                    S=allowed(0,a,f,h,k,e)
                    if not S:
                        continue
                    for u in subs[z^a]:
                        U=allowed(1,u,t,h,k,e)
                        if not U:
                            continue
                        inner=z^a^u
                        for ss,uu in groups(M,rem,inner):
                            if not (ss&S and uu&U):
                                continue
                            s=next(ones(ss&S))
                            v=next(ones(uu&U))
                            words=[v]; masks=[]
                            d=rem
                            for j in range(M-1,0,-1):
                                d-=cost[v]
                                q,v=next((q,x) for q in subs[inner] for x in pred[q][v]
                                         if H(j)[d][inner^q][x] & (1<<s))
                                masks.append(q); words.append(v); inner^=q
                            assert v==s and inner==0 and d==cost[s]
                            words=[W[i] for i in [f,*reversed(words),t]]
                            masks=[a,*reversed(masks),u,c]
                            return dict(stats),(words,masks)
    return dict(stats),None

def audit(words,masks):
    b=len(words)
    assert reduce(or_,masks)==15
    vertices=[(h,x) for h,w in enumerate(words) for x in w]
    N=len(vertices)
    def red(v,w):
        h,x=v; g,y=w
        if h==g: return True
        if (g+1)%b==h: h,x,g,y=g,y,h,x
        return (h+1)%b==g and (x>y or (x==y and masks[h]&(1<<x)!=0))
    E=[[red(v,w) for w in vertices] for v in vertices]
    counts=[0,0,0]
    for s in combinations(range(N),5):
        for i,o in enumerate(orders):
            counts[i]+=all(E[s[u]][s[v]] for u,v in zip(o,o[1:]))
    for i in range(N):
        p=[int(j==i) for j in range(N)]
        for _ in range(b-1):
            p=[sum(p[h] for h in range(i,j) if not E[h][j]) for j in range(N)]
        counts[2]+=sum(p[j] for j in range(i+1,N) if not E[i][j])
    return counts

last=max(7,stable+2) if stable else len(hist)-1
for b in range(7,last+1):
    stats,found=test(b)
    print("b, target, closing-screen counts, survivor:",b,4*b-2,stats,found,flush=True)
    if found:
        cert=audit(*found)
        print("full graph F/R/blue:",cert,flush=True)
        assert cert==[0,0,0]
        break
else:
    if stable:
        print("All b >= 7 excluded at target in four-rank arbitrary-boundary-mask model.")
```
