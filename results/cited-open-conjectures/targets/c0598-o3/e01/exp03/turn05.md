```python
from itertools import combinations_with_replacement, permutations
from functools import reduce, lru_cache
from operator import xor, or_
from collections import Counter

# Rank lemma for balanced colouring. Represent a 2-by-2 binary matrix by
# its two columns. Two distinct nonzero columns are exactly full rank.
def rank2(a,b):
    return a != 0 and b != 0 and a != b

gl = list(permutations((1,2,3),2))
rank_counts = Counter(sum(rank2(a^x,b^y) for x,y in gl)
                      for a in range(4) for b in range(4))
assert min(rank_counts) > 0
print("number of invertible translates among six permutations, histogram:", rank_counts)

def syndrome(v):
    s = 0
    while v:
        t = v & -v
        s ^= (t.bit_length()-1) % 4
        v -= t
    return s

def coloured(d,n,sets,tokens):
    # Abstract positions 0..tokens-1, when present, are four fresh
    # path tokens all of colour zero. Colour the remaining positions so
    # the three sets have distinct syndromes, respecting the capacities.
    m = 4*n
    typ = {}
    for i in range(tokens,m):
        a,b,c = (int(i in S) for S in sets)
        typ.setdefault((a^b) + 2*(a^c), i)
    assert len(typ)>=3, (d,n,tokens,[len(S) for S in sets],typ)
    special = list(typ.values())[:3]
    rest = [i for i in range(tokens,m) if i not in special]
    physical = [4*i for i in range(tokens)]
    free = sorted(set(range(m))-set(physical)-{1,2,3})
    mapping = dict(zip(rest,free))
    for perm in permutations((1,2,3)):
        mapping.update(zip(special,perm))
        v = tuple(sum(1<<mapping[i] for i in S) for S in sets)
        if len(set(map(syndrome,v)))==3:
            return v, tuple(1<<i for i in physical)
    raise AssertionError("balanced colouring failed")

def verify_path(w,d,n,iv):
    assert len(set(w))==6 and all(v.bit_count()==d and v.bit_length()<=4*n for v in w)
    for i,x in enumerate(w):
        for j in range(i):
            y=w[j]
            s=syndrome(x)^syndrome(y)
            h=d-(x&y).bit_count()
            assert (not s or not(iv[s][0]<=h<=iv[s][1])) == (i==j+1)

@lru_cache(None)
def path_core(d,n,a,b,c):
    # AB and BC bridges fall just below their assigned intervals; AC
    # need only be a nonedge. a,b,c are the sorted lower endpoints.
    ac=max(a,c-b+1)
    k=d-1
    ab,bc,ca=d-c,d-b,d-ac
    tr=max(0,ab+bc-k,bc+ca-k,ca+ab-k)
    mult=[0]*8
    mult[7]=tr
    mult[3],mult[6],mult[5]=ab-tr,bc-tr,ca-tr
    for bit in (1,2,4):
        mult[bit]=k-sum(mult[j] for j in (3,5,6,7) if j&bit)
    assert min(mult)>=0 and sum(mult)+4<=4*n
    slots=[j for j in range(1,8) for _ in range(mult[j])]
    sets=[{i for i,j in enumerate(slots,4) if j&bit} for bit in (1,2,4)]
    (A,B,C),(p,q,s,u)=coloured(d,n,sets,4)
    w=(A|p,A|q,B|q,B|s,C|s,C|u)
    sa,sb,sc=map(syndrome,(A,B,C))
    # Verify against the strongest interval claim this construction makes.
    verify_path(w,d,n,{sa^sb:(c,d),sb^sc:(b,d),sc^sa:(a,ac)})
    return ac

@lru_cache(None)
def exception_path(d,n):
    assert 4*n==2*d+2 and d>=5 and d%2==1
    def mask(s):
        return sum(1<<i for i in s)
    X,Y=mask((0,1,2,3)),mask((6,7,10,11))
    p,q=X|1<<4,X|1<<8
    t,u=Y|1<<5,Y|1<<9
    r,s=q^1^1<<6,t^1<<6^1<<1
    w=[p,q,r,s,t,u]
    for j in range(3,n):
        for i in range(6):
            w[i]|=(3 if i<3 else 12)<<(4*j)
    # First check all intervals with lower endpoint 2 and upper >= d-1:
    # bridges must have distance 1; all other low-difference cross pairs
    # must have distances in [2,d-1].
    for i in range(6):
        for j in range(i):
            df=syndrome(w[i])^syndrome(w[j])
            h=d-(w[i]&w[j]).bit_count()
            if df in (2,3):
                assert h==1 if i==j+1 else 2<=h<=d-1
    verify_path(w,d,n,{1:(d,d),2:(2,d-1),3:(2,d-1)})
    return tuple(hex(v) for v in w)

@lru_cache(None)
def cop_certificate(d,n,mode):
    m=4*n
    if mode=="gap":
        sets=[set(range(d-1))|{i} for i in range(d-1,d+2)]
    elif mode=="cover":
        sets=[{(i+j*d)%m for i in range(d)} for j in range(3)]
    else:
        sets=[set(range(d)),set(range(d,2*d)),set(range(1,d+1))]
    v,_=coloured(d,n,sets,0)
    assert all(x.bit_count()==d for x in v)
    if mode=="gap":
        assert all((v[i]&v[j]).bit_count()==d-1 for i,j in ((0,1),(0,2),(1,2)))
    elif mode=="cover":
        assert reduce(or_,v).bit_count()==m
    else:
        assert not(v[0]&v[1])
    return True

def decide(d,n,T):
    m=4*n
    (a,A),(b,B),(c,C)=T
    if c>min(A,B,C)+1:
        assert cop_certificate(d,n,"gap")
        return "dom:gap"
    if a+b+c>=m:
        # m<=3d, so three cyclic blocks cover. Sum of distances to
        # any robber <=2d<m, whereas an undominated robber needs >=m.
        assert 2*d<m<=3*d and cop_certificate(d,n,"cover")
        return "dom:cover"
    if m==2*d+2 and c==d:
        if b>=3:
            # Give the two disjoint cops the two largest lower endpoints
            # by linearly permuting colours. Their distances sum <=m-d.
            assert b+c>m-d and cop_certificate(d,n,"disjoint")
            return "dom:disjoint"
        assert a==b==2 and min(A,B)>=d-1 and exception_path(d,n)
        return "P6:exception"
    ac=path_core(d,n,a,b,c)
    assert a<=ac<=A
    return "P6:core"

print("exception seed",exception_path(5,3))
for d in range(4,15):
    iv=[(a,b) for a in range(2,d+1) for b in range(a,d+1)]
    TT=list(combinations_with_replacement(iv,3))
    total=Counter()
    for n in range(max(4,d//2+1),max(4,(3*d+4)//4)+1):
        stat=Counter(decide(d,n,T) for T in TT)
        assert sum(stat.values())==len(TT)
        total.update(stat)
    print("d",d,"triples",len(TT),"(n,triple) certificates",dict(total),flush=True)
print("distinct generic six-set certificates verified:",path_core.cache_info().currsize)
print("distinct exceptional six-set certificates verified:",exception_path.cache_info().currsize)
print("distinct three-cop placements verified:",cop_certificate.cache_info().currsize)
```
