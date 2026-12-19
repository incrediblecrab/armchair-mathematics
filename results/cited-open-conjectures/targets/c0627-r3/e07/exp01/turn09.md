```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic

# m=5 forces nine disjoint pairs in some nonzero direction d on the
# 32 distinct residual parities. The other 14 supply two planes.
# The nine paired sites project to nine DISTINCT points of F2^5.
# Test the affine dependencies of those nine points by reopening
# one endpoint of every pair in a dependency, not just whole pairs.
start = monotonic()
ALL = (1 << 64)-1
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
LOW=[sum(1<<x for x in range(64) if not x&(1<<i)) for i in range(6)]
@lru_cache(maxsize=150000)
def tr(s,x):
    if s==0 or s==ALL: return s
    for i in bits(x):
        z=1<<i
        s=((s&LOW[i])<<z)|((s&(ALL^LOW[i]))>>z)
    return s

root=((0,),(),(),(),(),())
def equiv(A,B):
    ca,ga,ha=A[2:5]
    cb,gb,hb=B[2:5]
    opt=[[j for j,h in enumerate(hb) if h==v] for v in ha]
    order=sorted(range(len(ca)), key=lambda i:len(opt[i]))
    def rec(k,used,cells):
        if k==len(order): return True
        i=order[k]
        seen=set()
        for j in opt[i]:
            if used&(1<<j) or cb[j] in seen: continue
            seen.add(cb[j])
            nxt=[]
            for x,y in cells:
                p,q=x&ca[i],y&cb[j]
                if p.bit_count()!=q.bit_count(): break
                if p: nxt.append((p,q))
                if p!=x: nxt.append((p^x,q^y))
            else:
                if rec(k+1,used|(1<<j),nxt): return True
        return False
    return rec(0,0,list(zip(ga,gb)))
def extend(old,a,b):
    n=a+b
    top=1<<(n-1)
    pm=(1<<a)-1
    bw=[16*(x&pm).bit_count()+(x>>a).bit_count() for x in range(top*2)]
    bad=[k//16+2*(k%16) in (4,12,20) for k in bw]
    buckets=defaultdict(list)
    def insert(W,F,C,L):
        groups={}
        for i,x in enumerate(W):
            k=bw[x]
            groups[k]=groups.get(k,0)|(1<<i)
        keys=sorted(groups)
        G=tuple(groups[k] for k in keys)
        H=tuple((int(i>=a),tuple((v&g).bit_count() for g in G)) for i,v in enumerate(C))
        key=(tuple((k,g.bit_count()) for k,g in zip(keys,G)),tuple(sorted(H)))
        o=(W,F,C,G,H,L)
        if not any(equiv(o,p) for p in buckets[key]): buckets[key].append(o)
    for W,F,C,_,__,L in old:
        if len(F)<6: insert(W,F+(n-1,),C+(0,),L+(1<<len(F),))
        reps=[0]
        for j in F: reps += [x|(1<<j) for x in reps]
        h=len(W)
        full=(1<<h)-1
        for label,v in enumerate(reps):
            p=v|top
            if any(bad[x^p] for x in W): continue
            nc=tuple(c|((c^(full if v&(1<<i) else 0))<<h) for i,c in enumerate(C))+(full<<h,)
            insert(W+tuple(x^p for x in W),F,nc,L+(label,))
    return [p for bucket in buckets.values() for p in bucket]

def layers(A,C):
    D=[1]+[0]*20
    for v,w in [(v,1) for v in A]+[(v,2) for v in C]:
        for k in range(20,w-1,-1): D[k]|=tr(D[k-w],v)
    return D

def configs(B,C):
    dummy=len(C)
    @lru_cache(None)
    def dom(i,j,d):
        D=layers(B,[v for k,v in enumerate(C) if k not in (i,j)])
        s=tr(ALL^(D[2]|D[10]|D[18]),d)
        if i!=dummy: s &= tr(s,C[i]^d)
        if j!=dummy: s &= tr(s,C[j]^d)
        return s
    for i,j in combinations(range(len(C)),2):
        for d in range(1,64):
            e=dom(i,j,dummy if False else d)
            if not e: continue
            f,g=dom(i,dummy,d),dom(j,dummy,d)
            if not f or not g: continue
            for y in bits(e):
                for z in bits(f&tr(g,y)):
                    # Undo the subtraction of d from every pair sum
                    # and 2d from each independent quartet. A common
                    # shift of A does not alter this test: for each
                    # partial parity, the number of selected A positions
                    # has fixed parity, shifting its whole allowed layer.
                    A=tuple(sorted((d,C[i],y^d,y^C[j],z^d)))
                    U=tuple(sorted(v^d for k,v in enumerate(C) if k not in (i,j)))
                    yield d,A,U

# All possible 3-dimensional subkernels of the augmented parity map
# on nine positions. Its rank is <= 1+5, so some such kernel exists.
# Reject weight two (the nine sites in the quotient are distinct).
words=[x for x in range(1,512) if x.bit_count() in (4,6,8)]
ws=set(words)
codes=set()
for a,b in combinations(words,2):
    if a^b not in ws: continue
    for c in words:
        if c<=b: continue
        vals=(a,b,c,a^b,a^c,b^c,a^b^c)
        if all(x in ws for x in vals): codes.add(tuple(sorted(vals)))
codes=sorted(codes)
BY={w:bytearray((len(codes)+7)//8) for w in words}
for k,K in enumerate(codes):
    for w in K: BY[w][k//8]|=1<<(k%8)
BY={w:int.from_bytes(a,"little") for w,a in BY.items()}
FULL=(1<<len(codes))-1
print("distinct labelled 3-dimensional quotient subkernels",len(codes),flush=True)

# For fixed I in the projected affine kernel, choose base endpoints
# whose parities XOR to zero. A half-selection has EVEN sum 2c for an
# even number of endpoint switches, or ODD sum d+2c for an odd number.
# Each complementary half must also be allowed. Four switch patterns
# s, s+ij, s+ik, s+jk have half-label XOR exactly d: only endpoint i
# contributes a second difference, equal to 2d before division.
def fourxor(S,d):
    if not S: return False
    P=0
    for v in bits(S): P|=tr(S,v)
    return bool(P&tr(P,d))

def compatible(B,A,U,d):
    D=layers(A,U)
    # Restricted sums of the unbroken offset pairs, by exact count.
    @lru_cache(None)
    def out(mask):
        if not mask: return (1,)
        b=mask&-mask
        L=out(mask^b)
        x=B[b.bit_length()-1]
        return tuple(v|tr(w,x) for v,w in zip((*L,0),(0,*L)))
    possible=FULL
    for I in words:
        if not possible&BY[I]: continue
        j=I.bit_count()
        X=d if j%4==2 else 0
        for i in bits(I): X^=B[i]
        L=out(511^I)
        for odd in (0,1):
            fail=0
            for o in range(odd,len(L),2):
                carry=d if (o+odd)%4==2 else 0
                t=0
                for target in (4,12,20):
                    k=target-j//2-o
                    if 0<=k<len(D): t|=D[k]
                if t:
                    for v in bits(L[o]): fail|=tr(t,v^carry)
                if fail==ALL: break
            ok=ALL^fail
            ok &= tr(ok,X^(d if odd else 0))
            if not fourxor(ok,d):
                possible &= ~BY[I]
                break
        if not possible: return 0
    return possible.bit_count()

O=[root]
for a in range(1,10): O=extend(O,a,0)
for b in range(1,5): O=extend(O,9,b)
assert len(O)==368
classes=[]
for o in O:
    B=o[-1][:9]
    C=o[-1][9:]
    # Deduplicate first, so that a prefix of each fibre is well-defined.
    cfg=sorted(set(configs(B,C)))
    if cfg: classes.append((B,C,cfg))
print("splittable base classes",len(classes),"normalized marked configurations",
      sum(len(p) for _,__,p in classes),"fibre-size histogram",
      dict(sorted(Counter(len(p) for _,__,p in classes).items())),flush=True)
assert len(classes)==78

# Round-robin across fibres. A timeout does not eliminate a class.
seen=Counter()
surv=Counter()
first=None
for depth in range(max(len(p) for _,__,p in classes)):
    for i,(B,C,cfg) in enumerate(classes):
        if len(cfg)<=depth: continue
        d,A,U=cfg[depth]
        count=compatible(B,A,U,d)
        seen[i]+=1
        if count:
            surv[i]+=1
            if first is None: first=(i,B,A,U,d,count)
        if monotonic()-start>263: break
    if depth in (0,3,15,63) or monotonic()-start>263:
        print("depth",depth,"examined",sum(seen.values()),"passed",sum(surv.values()),
              "entire fibres eliminated",sum(seen[i]==len(p) and not surv[i]
                for i,(_,__,p) in enumerate(classes)),
              "fibres with a survivor",len(surv),"first (i,B,A,U,d,subkernels)",first,
              "sec",round(monotonic()-start,1),flush=True)
    if monotonic()-start>263: break
print("final examined/passed",sum(seen.values()),sum(surv.values()),
      "all fibres exhausted",all(seen[i]==len(p) for i,(_,__,p) in enumerate(classes)),
      "fully eliminated class indices",
      [i for i,(_,__,p) in enumerate(classes) if seen[i]==len(p) and not surv[i]],
      flush=True)
```
