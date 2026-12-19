```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random

# Compute the entire margin-one fiber on a prefix facet by extracting the
# first transverse coefficient of the Weyl character formula. This includes
# non-gap-separated defects and does not assume off-facet factorization.
n = 8
V = [(i,j) for i in range(9) for j in range(i,9)]
def vec(terms):
    z = Counter()
    for v,c in terms:
        z[v] += c
    return tuple(z[v] for v in V)
for r in range(1,8):
    sl = [vec([((a+1,b+1),1),((a,b),1),((a+1,b),-1),((a,b+1),-1)])
          for a in range(r) for b in range(r,8)]
    f = vec([((0,r),1),((r,8),1),((0,8),-1),((r,r),-1)])
    assert tuple(map(sum,zip(*sl))) == f

def dominant(a):
    return all(x>=y for x,y in zip(a,a[1:]))

@cache
def lr(l,m,v):
    # Determinant twists allow all integral dominant GL signatures,
    # including a negative last part after taking a dual-vector Pieri step.
    assert len(l)==len(m)==len(v) and all(map(dominant,(l,m,v)))
    if sum(l)+sum(m)!=sum(v):
        return 0
    L = tuple(x-l[-1] for x in l)
    M = tuple(x-m[-1] for x in m)
    N = tuple(x-l[-1]-m[-1] for x in v)
    if any(max(x,y)>z for x,y,z in zip(L,M,N)):
        return 0
    return tableau(L,M,N)

@cache
def tableau(l,m,v):
    @cache
    def rows(i,used,prev):
        if i==len(l):
            return int(used==m)
        left,right = l[i],v[i]
        cur = [0]*(right-left)
        cnt = list(used)
        def fill(t,hi):
            if t<left:
                return rows(i+1,tuple(cnt),tuple(cur))
            bot = prev[t-l[i-1]]+1 if i and t>=l[i-1] else 0
            ans = 0
            for a in range(bot,min(i,hi)+1):
                if cnt[a]>=m[a] or (a and cnt[a]>=cnt[a-1]):
                    continue
                cnt[a]+=1
                cur[t-left]=a
                ans+=fill(t-1,a)
                cnt[a]-=1
            return ans
        return fill(right-1,i)
    return rows(0,(0,)*len(l),())

def shift(w,i,z):
    return w[:i]+(w[i]+z,)+w[i+1:]

def block_terms(ws,leg,upper):
    # Attach V* to either input in the upper block, or V to the
    # output by adjunction. Reverse V and V* in the lower block.
    sign = (1 if leg==2 else -1)*(1 if upper else -1)
    terms = {}
    for i in range(len(ws[0])):
        w = shift(ws[leg],i,sign)
        if dominant(w):
            z = list(ws)
            z[leg] = w
            terms[i] = lr(*z)
    return terms

def coefficient(l,m,v,r):
    assert sum(l[:r])+sum(m[:r])-sum(v[:r])==1
    A = tuple(w[:r] for w in (l,m,v))
    B = tuple(w[r:] for w in (l,m,v))
    ta = [block_terms(A,k,True) for k in range(3)]
    tb = [block_terms(B,k,False) for k in range(3)]
    assert len(set(map(lambda d:sum(d.values()),ta)))==1
    assert len(set(map(lambda d:sum(d.values()),tb)))==1
    SA,SB = sum(ta[2].values()),sum(tb[2].values())
    # In chi_l chi_m times the Weyl denominator, cross-block roots
    # contribute prod_{i<=r<j}(1-x_j/x_i)^(-1). Its degree-one term
    # is the character of V_A^* tensor V_B. In either shifted input
    # alternant, a non-Levi coset costs >=1+gap_r. A degree-one coset
    # exists iff gap_r=0; it is the single interchange of the two
    # adjacent cut indices, with minus sign. Thus exactly these terms
    # must be removed. This calculation also applies when BOTH gaps vanish.
    sub = [ta[k][r-1]*tb[k][0] for k,w in enumerate((l,m))
           if w[r-1]==w[r]]
    return SA*SB-sum(sub),SA,SB,sub

# Independently verify all Horn lifts needed for the unbounded positivity
# bounds below. Upper-block proper facets lift unchanged; lower-block
# proper facets lift by adjoining [r] on all three sides. A one-cell
# correction changes a proper block margin by at most one. On an integral
# Horn-strict boundary of prefix margin one, upper shifted margins are
# >=0; lower unshifted margins are lifted margins MINUS one, and their
# corrections (bottom input +1 or bottom output -1) are nonnegative.
def horns(k):
    out=set()
    for size in range(1,k):
        shape={}
        by={}
        for ii in combinations(range(k),size):
            mask=sum(1<<j for j in ii)
            w=tuple(reversed([a-b for b,a in enumerate(ii)]))
            shape[mask]=w
            by.setdefault(sum(w),[]).append(mask)
        for I,x in shape.items():
            for J,y in shape.items():
                for K in by.get(sum(x)+sum(y),()):
                    z=shape[K]
                    if any(max(a,b)>c for a,b,c in zip(x,y,z)):
                        continue
                    if lr(x,y,z)==1:
                        out.add((I,J,K))
    return out

H={k:horns(k) for k in range(1,9)}
assert len(H[8])==8499
for r in range(1,8):
    assert H[r]<=H[8]
    pre=(1<<r)-1
    assert all(tuple((s<<r)|pre for s in h) in H[8] for h in H[8-r])
    assert (pre,pre,pre) in H[8]
print("Verified seven actual prefix puzzle identities, 8,499 rigid rank-eight forms,",
      "and every upper/lower proper Horn lift.",flush=True)

# Validate the coefficient, including both negative corrections, against
# unsplit LR enumeration. Cover each cut equality pattern at every rank,
# with 35 positive fibers plus additional zero fibers.
rng=Random(1611839)
audit=Counter()
first={}
for r in range(1,8):
    for equal,wanted in ((0,1),(1,1),(2,1),(3,2)):
        done=0
        for trial in range(20000):
            lg=[rng.randrange(3) for _ in range(7)]
            mg=[rng.choice([0,0,0,1]) for _ in range(7)]
            lg[r-1]=0 if equal&1 else rng.randrange(1,3)
            mg[r-1]=0 if equal&2 else 1
            l=tuple(sum(lg[j:]) for j in range(8))
            m=tuple(sum(mg[j:]) for j in range(8))
            d=list(m)
            src=rng.randrange(r); dst=rng.randrange(r,8)
            if d[src]==0:
                continue
            d[src]-=1;d[dst]+=1
            for _ in range(2):
                block=list(range(r)) if rng.randrange(2) else list(range(r,8))
                i,j=rng.choice(block),rng.choice(block)
                if d[i]:
                    d[i]-=1;d[j]+=1
            v=tuple(a+b for a,b in zip(l,d))
            if not dominant(v):
                continue
            c,sa,sb,sub=coefficient(l,m,v,r)
            assert c==lr(l,m,v),(l,m,v,r,c,lr(l,m,v),sub)
            audit[r,equal,bool(c)]+=1
            if c:
                first.setdefault(equal,(r,l,m,v,c,sa,sb,sub))
                done+=1
                if done==wanted:break
        assert done==wanted,(r,equal,done)
print("Independent unsplit LR comparisons:",sum(audit.values()),
      "positive:",sum(v for (r,e,pos),v in audit.items() if pos),
      "one positive audit per correction pattern:",first,flush=True)

# On the strict domain each Pieri term is a POSITIVE integer by the
# verified Horn lifts, the block trace equalities, and saturation.
# Thus there are lower bounds U,L on SA,SB from the *best of all three
# attachments*, chosen independently in the two blocks. If one input k
# is flat, its one subtracted product is a0*b0, where
# SA-a0>=u and SB-b0>=v for the other attachments ON THAT SAME LEG.
# SA*SB-a0*b0 >= U*v+L*u-u*v. With both flat, take no new bound.
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def defect(m):
    return sum(k*(k-1)//2 for k in Counter((m>>i).bit_count() for i in range(8)).values())
D=list(map(defect,range(128)))
classes=[t for t in combinations_with_replacement(range(128),3) if
         t<=tuple(sorted(rev[m] for m in t)) and sum(D[m] for m in t)<=11]
assert len(classes)==34304

def bounds(x,y,z,r):
    # x,y,z are the PHYSICAL lambda,mu,nu gap masks, not invariant masks.
    bit=1<<(r-1); pre=bit-1; post=127^(pre|bit)
    old=max((x&(pre|bit)).bit_count()*(y&(bit|post)).bit_count(),
            (y&(pre|bit)).bit_count()*(x&(bit|post)).bit_count())
    upper=[(w&pre).bit_count() for w in (x,y,z)]
    lower=[(w&post).bit_count() for w in (x,y,z)]
    U=1+max(upper);L=1+max(lower)
    flat=[k for k,w in enumerate((x,y)) if not w&bit]
    if not flat:
        new=U*L
    elif len(flat)==1:
        k=flat[0]; u,v=upper[k],lower[k]
        new=U*v+L*u-u*v
    else:
        new=0
    return old,new

counts=Counter(); distribution=Counter(); unmatched=[]
for t in classes:
    nw=0
    for o in range(3):
        x,y=[t[k] for k in range(3) if k!=o]
        z=rev[t[o]]
        for r in range(1,8):
            old,b=bounds(x,y,z,r)
            assert (old,b)==bounds(rev[x],rev[y],rev[z],8-r)
            counts[r,old>=4,max(old,b)>=4]+=1
            nw+=int(max(old,b)>=4)
            if t==(5,127,127) and old<4:
                unmatched.append((o,r,old,b))
    distribution[nw]+=1
old=sum(v for (r,a,b),v in counts.items() if a)
new=sum(v for (r,a,b),v in counts.items() if b)
assert old==637094
print("Additional exactly empty labeled prefix incidences by rank:",
      [counts[r,False,True] for r in range(1,8)])
print("Combined prefix incidences excluded:",new,"of",21*len(classes),
      "; gain over gap-separated defects:",new-old)
print("Classes by number of completed prefix incidences:",sorted(distribution.items()))
print("Formerly undecided unmatched prefix incidences (output,rank,old,new):",unmatched)
```
