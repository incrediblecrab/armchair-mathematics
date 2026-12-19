```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

# Obtain additional, provably disjoint Co1 class masses from the frame
# stabilizer. The three nonzero Leech/2Leech orbits correspond to norm-4
# lines, norm-6 lines, and frames. Subtract the first two fixed counts
# from the fixed-space size to obtain the third, without listing frames.
G = 4157776806543360000
M = 244823040
full = 2**24-1
shift = list(range(1,23))+[0,23]
inv = [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0]
tr = [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]
P=PermutationGroup([Permutation(p) for p in (shift,inv,tr)])
assert P.order()==M
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
bs=[(pol<<j)|((pol.bit_count()%2)<<23) for j in range(12)]
code={0}
for w in bs:
    code |= {x^w for x in code}
octads=sorted(w for w in code if w.bit_count()==8)
dodecads=sorted(w for w in code if w.bit_count()==12)

def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def img(p,w):
    return sum(1<<p[i] for i in bits(w))
def cycles(p):
    seen=set()
    out=[]
    for i in range(len(p)):
        if i not in seen:
            c=[]
            while i not in seen:
                c.append(i)
                seen.add(i)
                i=p[i]
            out.append(c)
    return out
def powp(cs,e):
    y=list(range(24))
    for c in cs:
        for i,k in enumerate(c):
            y[k]=c[(i+e)%len(c)]
    return y
def shape(p):
    return tuple(sorted(map(len,cycles(p))))

# Exact rational-class masses measured in the M24 degree-24 model.
mass_spec = [
({1:24},1),({1:8,2:8},11385),({2:12},31878),({1:6,3:6},226688),
({3:8},485760),({1:4,2:2,4:4},1912680),({2:4,4:4},637560),
({4:6},2550240),({1:4,5:4},4080384),({1:2,2:2,3:2,6:2},10200960),
({6:4},10200960),({1:3,7:3},11658240),({1:2,2:1,4:1,8:2},15301440),
({2:2,10:2},12241152),({1:2,11:2},22256640),({2:1,4:1,6:1,12:1},20401920),
({12:2},20401920),({1:1,2:1,7:1,14:1},34974720),({1:1,3:1,5:1,15:1},32643072),
({3:1,21:1},23316480),({1:1,23:1},21288960)]
masses={tuple(sorted(k for k,a in ds.items() for _ in range(a))):m for ds,m in mass_spec}
assert sum(masses.values())==M
rng=Random(423)
reps={shape(list(range(24))):list(range(24))}
for _ in range(20000):
    p=P.coset_unrank(rng.randrange(M)).array_form
    cs=cycles(p)
    d=lcm(*map(len,cs))
    for e in range(1,d):
        if d%e==0:
            t=powp(cs,e)
            reps.setdefault(shape(t),t)
    if reps.keys()==masses.keys():
        break
assert reps.keys()==masses.keys()

E=np.eye(24,dtype=np.int64)
gen=[8*E[0]]+[4*(E[i]-E[0]) for i in range(1,24)]
gen += [np.array([2*((w>>j)&1) for j in range(24)]) for w in bs]
gen += [np.ones(24,dtype=np.int64)-4*E[0]]
Bm=hermite_normal_form(Matrix(np.array(gen).T))
assert abs(Bm.det())==2**36
Bi=np.array(8*Bm.inv(),dtype=np.int64)
B=np.array(Bm,dtype=np.int64)
assert np.array_equal(Bi@B,8*E)
bitweights=2**np.arange(24,dtype=np.int64)
def fixed_mod2(p,a):
    # g(e_i)=(-1)^a_i e_{p(i)}
    W=Bi[:,p]@((1-2*np.array([(a>>i)&1 for i in range(24)]))[:,None]*B)
    assert not (W%8).any()
    rows=(((W//8-E)%2)@bitweights).tolist()
    piv={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k not in piv:
                piv[k]=x
                break
            x^=piv[k]
    return 2**(24-len(piv))

def invariant_data(p):
    cs=cycles(p)
    masks=[sum(1<<k for k in c) for c in cs]
    # If all cycles in a support have even length, starting their sign
    # positive gives a parity determined by this alternating prefix mask.
    prefix=[sum(1<<k for j,k in enumerate(c) if (len(c)-1-j)%2) for c in cs]
    lens=list(map(len,cs))
    def desc(o):
        return tuple(j for j,m in enumerate(masks) if m&o)
    O=[desc(w) for w in octads if img(p,w)==w]
    D=[desc(w) for w in dodecads if img(p,w)==w]
    pairs=[desc(w) for i,j in combinations(range(24),2)
           if img(p,(w:=(1<<i)|(1<<j)))==w]
    ones=[j for j,c in enumerate(cs) if len(c)==1]
    triples=sum(1 for i,j,k in combinations(range(24),3)
                if img(p,(w:=(1<<i)|(1<<j)|(1<<k)))==w)
    cob={w^img(p,w) for w in code}
    ker=4096//len(cob)
    return cs,masks,prefix,lens,O,D,pairs,ones,triples,cob,ker

def counts(p,a,data):
    cs,masks,pref,lens,O,D,pairs,ones,triples,cob,ker=data
    d=lcm(*lens)
    # Is g^d scalar? The signs on each p-cycle are multiplied d/length times.
    md=[((a&m).bit_count()*(d//k))%2 for m,k in zip(masks,lens)]
    order=d if min(md)==max(md) else 2*d
    f4=f6=0
    for b in (a,a^full):
        good=[not ((b&m).bit_count()%2) for m in masks]
        parity=[(b&m).bit_count()%2 for m in pref]
        def num(S,target):
            if not all(good[j] for j in S):
                return 0
            if any(lens[j]%2 for j in S):
                return 1<<(len(S)-1)
            return (1<<len(S)) if sum(parity[j] for j in S)%2==target else 0
        # (4,4); (2^8); one 3 and twenty-three 1s.
        f4+=sum(1<<len(S) for S in pairs if all(good[j] for j in S))
        f4+=sum(num(S,0) for S in O)
        # Odd residues form an affine copy of the binary Golay code.
        odd=ker if img(p,b) in cob else 0
        f4+=odd*len(ones)
        # (4,2^8); (2^12); one 5 or three 3s among the odd coordinates.
        f6+=sum(num(S,1)*2*sum(j not in S and good[j] for j in ones) for S in O)
        f6+=sum(num(S,0) for S in D)+odd*(len(ones)+triples)
    assert f4%2==f6%2==0
    f4//=2
    f6//=2
    frames=fixed_mod2(p,a)-1-f4-f6
    assert frames>0,(shape(p),a,f4,f6,frames)
    return order,f4,f6,frames

events=Counter()
for sh,m in sorted(masses.items(),key=lambda z:-lcm(*z[0])):
    p=reps[sh]
    data=invariant_data(p)
    cob=data[-2]
    trivial=cob|{w^full for w in cob}
    left=set(code)
    groups=Counter()
    if sh==(1,)*24:
        # M24 is transitive on octads and on dodecads; sign reversal
        # exchanges weight 8 and 16 and exchanges zero and all-ones.
        buckets=defaultdict(list)
        for w in code:
            buckets[min(w.bit_count(),24-w.bit_count())].append(w)
        items=[(min(v),len(v)) for v in buckets.values()]
    else:
        items=[]
        while left:
            a=min(left)
            cos={a^k for k in trivial}
            assert cos<=left
            left-=cos
            items.append((a,len(cos)))
    assert sum(k for a,k in items)==4096
    for a,k in items:
        groups[counts(p,a,data)]+=k
    for (d,f4,f6,ff),k in groups.items():
        events[d,f4,f6,ff]+=Fraction(m*k,M*4096*ff)
    print("M24 order",lcm(*sh),"shape",dict(Counter(sh)),
          "lift buckets",len(items),"fixed-count types",len(groups),flush=True)

covered=sum(events.values())
assert events[1,98280,8386560,8292375]==Fraction(1,G)
print("Frame action exact delta",1-covered,"D",G*(1-covered),flush=True)
assert 1-covered==Fraction(4410803344,7836294375)
old={1:Fraction(1,G),2:Fraction(2531,980995276800),3:Fraction(17,176359680),
     4:Fraction(821,11612160),5:Fraction(17,180000),6:Fraction(43,103680),
     7:Fraction(1,1176),8:Fraction(13,6144),9:Fraction(1,486),10:Fraction(23,2400),
     11:Fraction(1,66),12:Fraction(77,5184),14:Fraction(1,56),15:Fraction(2,45),
     16:Fraction(1,32),18:Fraction(1,54),20:Fraction(3,40),23:Fraction(2,23),
     24:Fraction(1,16),28:Fraction(1,28),30:Fraction(1,15)}
new=Counter(old)
for (d,f4,f6,ff),m in events.items():
    if f4==0:
        new[d]+=m
assert all((G*v).denominator==1 for v in new.values()) and sum(new.values())<=1
print("Co1 visible mass on union of short-line and frame stabilizers, by order:")
print({d:str(m) for d,m in sorted(new.items())})
print("Total visible",sum(new.values()),"unseen",1-sum(new.values()))
for name,h in [("3^6:2.M12",3**6*2*95040),("(A9 x S3)",181440*6),
    ("(A4 x G2(4)):2",12*251596800*2),("(A5 x J2):2",60*604800*2),
    ("(A6 x U3(3)).2",360*6048*2),("3.Suz:2",3*448345497600*2),
    ("2^(1+8).O8+(2)",512*348364800),("U6(2):S3",9196830720*6),
    ("2-local, odd divisors at most 3,5,7",2**20*3**4*5**2*7)]:
    miss=[d for d in new if h%d]
    lb=sum((new[d] for d in miss),Fraction())
    print(name,"orders missed",sorted(miss),"delta >=",lb,
          "EXCLUDED" if 325*lb>=89 else "inconclusive")
```
