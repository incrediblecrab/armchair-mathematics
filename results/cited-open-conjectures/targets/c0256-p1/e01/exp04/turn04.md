```python
from itertools import product, permutations
from random import Random

# Three full rows, five exceptional rows. On each exceptional row choose
# at most one lift of each antipodal pair, hence the doubles are exactly F.
B, H = 8, 16
N = B*H
mask = (1 << N)-1
Flist = [(1,4,7),(3,4,5)]
def fullmask(F):
    return sum(1 << x for x in range(N) if x%B in F)

def bits(v):
    while v:
        q = v & -v
        yield q.bit_length()-1
        v -= q

def back(v,z):
    return (v >> z) | ((v << (N-z)) & mask)

def bad(A, cutoff=N):
    ans = []
    for z in bits(A):
        D = A & back(A,z)
        if any(D & back(D,x) for x in bits(D)):
            ans.append(z)
            if len(ans) > cutoff:
                break
    return ans

# (start, length, split): the first split points stay in place,
# and the remaining points move to their antipodes. This makes <=2 runs.
def pointmask(r,s,k,c):
    return sum(1 << (r+B*((s+j+(H//2 if j>=c else 0))%H))
               for j in range(k))
tab = {(r,s,k,c):pointmask(r,s,k,c)
       for r,s,k in product(range(B),range(H),range(1,H//2+1))
       for c in range(k+1)}
def getA(F,R,P):
    return fullmask(F) | sum(tab[(r,)+p] for r,p in zip(R,P))

rng = Random(260103)
best = N
record = None
def check(F,R,P):
    global best,record
    A = getA(F,R,P)
    if A&1 or not (A >> (N//2))&1:
        return None
    b = bad(A,best)
    if len(b)<best:
        best=len(b)
        record=F,R,P
    return len(b)

grid_trials = 0
for F in Flist:
    assert not any((a+b)%B in F for a,b in product(F,repeat=2))
    R = tuple(r for r in range(B) if r not in F)
    # Exhaust length vectors totaling 81 with 41 or 42 odds. All five
    # exceptional rows have positive lengths <=8. Independently place
    # their starting endpoints on the quarter grid, including wraparound.
    for odd_extra in (9,10):
        even_lengths = sorted(set(permutations((8,8,25-odd_extra+0-8))))
        # Total exceptional length 33, so third even length = 17-odd_extra.
        for E in even_lengths:
            assert sum(E)==33-odd_extra
            for k in range(1,9):
                if not 1<=odd_extra-k<=8:
                    continue
                ev,od = iter(E),iter((k,odd_extra-k))
                K = tuple(next(od) if r%2 else next(ev) for r in R)
                for S in product(range(0,H,H//4),repeat=5):
                    P=tuple((s,l,l) for s,l in zip(S,K))
                    if check(F,R,P) is not None:
                        grid_trials+=1
print("one-run quarter-grid candidates",grid_trials,"minimum bad shifts",best,
      "minimizer",record,flush=True)

# Search two-run neighbours without losing the exact size, parity count
# or sum-free doubles. A rejected candidate cannot improve the incumbent.
two_trials=0
for _ in range(18000):
    F,R,P=record
    P=list(P)
    for i in rng.sample(range(5),rng.randint(1,5)):
        s,k,c=P[i]
        P[i]=(rng.randrange(H),k,rng.randrange(k+1))
    if check(F,R,tuple(P)) is not None:
        two_trials+=1
F,R,P=record
A=getA(F,R,P)
bb=bad(A)
assert len(bb)==best and N//2 not in bb and A.bit_count()==81
print("two-run feasible proposals",two_trials,"best",best,
      "F",F,"remaining rows",R,"(start,length,split)",P,flush=True)

# Exact piecewise-affine verifier, independent of bit rotations.
# Each output pair is an inclusive range of high coordinates of bad shifts.
def union(iv):
    out=[]
    for a,b in sorted(iv):
        if out and a<=out[-1][1]+1:
            out[-1]=(out[-1][0],max(out[-1][1],b))
        else:
            out.append((a,b))
    return out

def rows_at(L):
    h=H*L
    rows=[[(0,h-1)] if r in F else [] for r in range(B)]
    for r,(s,k,c) in zip(R,P):
        for a,b in ((s*L,(s+c)*L-1),((s+c+H//2)*L,(s+k+H//2)*L-1)):
            if a>b:
                continue
            if a//h==b//h:
                rows[r].append((a%h,b%h))
            else:
                rows[r].extend(((a%h,h-1),(0,b%h)))
        rows[r]=union(rows[r])
    return rows

# Clip [a,b] by m*t+d <= 0, with integer arithmetic.
def clip(a,b,m,d):
    if m>0:
        b=min(b,(-d)//m)
    elif m<0:
        a=max(a,-((-d)//(-m)))
    elif d>0:
        return 1,0
    return a,b

def exact(rows,h):
    ans=[]
    for i in range(B):
        ds=[[] for _ in range(B)]
        for r in range(B):
            carry=(r+i)//B
            for (p,q),(u,v),wrap in product(rows[r],rows[(r+i)%B],range(2)):
                U,V=u-carry+wrap*h,v-carry+wrap*h
                # Link section: max(p,U-t) <= xhigh <= min(q,V-t).
                for l,g in rows[i]:
                    cuts=sorted({l,g+1} | {j for j in (U-p,V-q) if l<j<=g})
                    for a,b1 in zip(cuts,cuts[1:]):
                        b=b1-1
                        lm,ld=(-1,U) if U-a>p else (0,p)
                        hm,hd=(0,q) if V-a>q else (-1,V)
                        a,b=clip(a,b,lm-hm,ld-hd)
                        if a<=b:
                            ds[r].append((a,b,lm,ld,hm,hd))
        hits=[]
        for r in range(B):
            for s in range(r,B):
                carry=(r+s)//B
                for X,Y,W in product(ds[r],ds[s],ds[(r+s)%B]):
                    a=max(X[0],Y[0],W[0]); b=min(X[1],Y[1],W[1])
                    if a>b:
                        continue
                    for wrap in range(2):
                        v=carry-wrap*h
                        # (X+Y+v) meets W, with both integer intervals closed.
                        l,g=clip(a,b,X[2]+Y[2]-W[4],X[3]+Y[3]+v-W[5])
                        l,g=clip(l,g,W[2]-X[4]-Y[4],W[3]-X[5]-Y[5]-v)
                        if l<=g:
                            hits.append((l,g))
        ans.append(union(hits))
    return ans

for L in (1,16,2**20):
    h=H*L
    rows=rows_at(L)
    intervals=exact(rows,h)
    size=sum(b-a+1 for row in rows for a,b in row)
    nbad=sum(b-a+1 for row in intervals for a,b in row)
    assert size==81*L and not any(a<=h//2<=b for a,b in intervals[0])
    if L==1:
        assert sorted(r+B*j for r,row in enumerate(intervals)
                      for a,b in row for j in range(a,b+1))==bb
        for z in bb[:1]:
            D=A&back(A,z)
            x=next(x for x in bits(D) if D&back(D,x))
            y=next(bits(D&back(D,x)))
            print("rejection witness",x,y,z,"subset sums",
                  [w%N for w in (x,y,z,x+y,x+z,y+z,x+y+z)])
    print("N",B*h,"size",size,"excess",size-5*B*h//8,
          "bad count",nbad,"bad high-coordinate ranges by row",intervals,flush=True)
```
