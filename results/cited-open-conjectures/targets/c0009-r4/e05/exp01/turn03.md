```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Full Y, c=15: cyclic order a,W,b,H, with a=v, b=u.
# Test *both entire anchor neighborhoods*, not just the common graph.
# For each rank word on W, independently exhaust the orders of the
# exclusive neighbors in each neighborhood. In each projection we color
# every compatible edge blue ONLY to determine which red paths are forced.
c = 15
profiles = tuple(p for p in product(range(7,10),repeat=3) if sum(p)>=25)
clock = monotonic()

def packed(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def forced(order,tab,full):
    n=len(order)
    edges=[[tab[x][y] for x,y in zip(order,order[g:])] for g in range(n)]
    F=G=[[full]*(n-g) for g in range(n)]
    for t in range(2,11):
        A,B=[None]*n,[None]*n
        A[t-2]=B[t-2]=[0]*(n-t+2)
        for g in range(t-1,n):
            A[g]=[a|(e&b) for a,e,b in zip(A[g-1],edges[g],G[g-1][1:])]
            B[g]=[b|(e&a) for b,e,a in zip(B[g-1][1:],edges[g],F[g-1])]
        F,G=A,B
    bad=0
    for g in range(9,n):
        bad |= F[g][-1] | G[g][0]
    return bad

def common_words(u):
    q=c-u
    for h in range(19-c):
        m=c-h
        masks=[]
        for mask in range(1,1<<m,2):
            s=mask.bit_count()
            if max(s,m-s)+h>9:
                continue
            free=matched=0
            for i in range(m):
                if mask>>i&1:
                    free+=1
                elif free:
                    free-=1
                    matched+=1
            if matched>=c-9:
                masks.append(mask)
        arr=np.array(masks,dtype=np.uint32)
        full=(1<<len(masks))-1
        src=[packed((arr>>i)&1) for i in range(m)]
        tab=[[full]*(m+1) for _ in range(m+1)]
        for i,j in combinations(range(m),2):
            tab[i][j]=tab[j][i]=full^(src[i]&~src[j])
        for holes in combinations(range(c),h):
            hole=set(holes)
            it=iter(range(m))
            rank=[m if i in hole else next(it) for i in range(c)]
            good=full^forced(rank[q:]+rank[:q],tab,full)
            while good:
                bit=good&-good
                mask=masks[bit.bit_length()-1]
                # 0=S=(1,2), 1=T=(2,3), 2=Z=(1,3)
                yield tuple(2 if i==m else 0 if (mask>>i)&1 else 1 for i in rank)
                good-=bit

@lru_cache(None)
def hpack(side,s,t,h,d):
    # All H words of the given degree in one bitset. Keep a bitset for
    # each individual rank-size profile so degrees can later be coupled.
    base=(s+h,t,1) if side=='A' else (1,s,t+h)
    size=d-1-c
    words=[]
    slices=[]
    for p in profiles:
        if sum(p)!=d: continue
        k=tuple(x-y for x,y in zip(p,base))
        if min(k)<0: continue
        if side=='B' and h and not k[1]: continue
        start=len(words)
        for ones in combinations(range(size),k[0]):
            ones=set(ones)
            rest=tuple(i for i in range(size) if i not in ones)
            for twos in combinations(rest,k[1]):
                twos=set(twos)
                word=tuple(1 if i in ones else 2 if i in twos else 3 for i in range(size))
                if side=='B':
                    # H_B precedes a and every common neighbor in N(b).
                    # Rank k>1 must have an earlier rank k-1 predecessor.
                    mx=0
                    for x in word:
                        if x>mx+1: break
                        mx=max(mx,x)
                    else:
                        words.append(word)
                else:
                    words.append(word)
        if len(words)>start:
            slices.append((p,((1<<(len(words)-start))-1)<<start))
    if not words: return None
    arr=np.array(words,dtype=np.uint8)
    full=(1<<len(words))-1
    same=[[0]*size for _ in range(size)]
    for i,j in combinations(range(size),2):
        same[i][j]=same[j][i]=packed(arr[:,i]>=arr[:,j])
    cross=[]
    for w in range(3):
        if side=='A':
            rw=(1,2,1)[w]
            cross.append([packed(arr[:,i]<=rw) for i in range(size)])
        else:
            rw=(2,3,3)[w]
            cross.append([packed(arr[:,i]>=rw) for i in range(size)])
    return full,same,cross,slices

def test_side(w,u,side):
    s,t,h=map(w.count,(0,1,2))
    q=c-u
    possible=[]
    for d in (25,26,27):
        codes=hpack(side,s,t,h,d)
        if codes is None: continue
        full,same,cross,slices=codes
        n=d-1-c
        partner=c+n
        tab=[[0]*d for _ in range(d)]
        for i,j in combinations(range(c),2):
            if (w[i],w[j])!=(0,1):
                tab[i][j]=tab[j][i]=full
        for i in range(n):
            x=c+i
            tab[partner][x]=tab[x][partner]=full  # exclusive, red to partner
            for j in range(i):
                tab[x][c+j]=tab[c+j][x]=same[j][i]
            for j,z in enumerate(w):
                tab[x][j]=tab[j][x]=cross[z][i]
        tail=tuple(range(q,c))
        head=tuple(range(q))
        H=tuple(range(c,c+n))
        # Fixed LINEAR order is W_tail, b, H, a, W_head.
        middle=(partner,)+H if side=='A' else H+(partner,)
        good=full^forced(tail+middle+head,tab,full)
        possible.extend(p for p,mask in slices if mask&good)
    return possible

for u in (3,4,2,5,1,6,7):
    if monotonic()-clock>205: break
    totals=Counter()
    by_h=Counter()
    pairs=Counter()
    example=None
    finished=True
    for w in common_words(u):
        if monotonic()-clock>260:
            finished=False
            break
        totals['W']+=1
        A=test_side(w,u,'A')
        B=test_side(w,u,'B')
        totals['A']+=bool(A)
        totals['B']+=bool(B)
        ok={(sum(p),sum(r)) for p in A for r in B
            if 0<=40-sum(p)-sum(r)+c<=c-10}
        if ok:
            totals['joint']+=1
            by_h[w.count(2)]+=1
            pairs.update(ok)
            if example is None:
                example=(''.join('STZ'[z] for z in w),A,B)
    print("full Y",(u,u+39-c),"complete",finished,dict(totals),
          "joint by Z",dict(sorted(by_h.items())),
          "joint by degree pair",dict(sorted(pairs.items())),
          "first projected survivor",example,
          "elapsed",round(monotonic()-clock,1),flush=True)
    if not finished: break
```
