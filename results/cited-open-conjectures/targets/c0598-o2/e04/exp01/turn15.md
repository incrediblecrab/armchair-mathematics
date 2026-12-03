```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
from math import comb as choose
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def game(A,k,open_cover=False,one_step=False):
    n=len(A); V=range(n); B=[a|1<<v for v,a in enumerate(A)]
    F=np.uint64((1<<n)-1)
    cover=np.asarray(A if open_cover else B,dtype=np.uint64)
    base=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        shape=[1]*k; shape[i]=n
        base &= ~cover.reshape(shape)
    S=base.copy(); sizes=[]
    C=list(cwr(V,k))
    while True:
        sizes.append(sum(int(S[c]).bit_count() for c in C))
        R=np.zeros_like(S)
        for r,z in enumerate(B):
            R |= ((S&np.uint64(z))!=0).astype(np.uint64)<<np.uint64(r)
        for ax in range(k):
            X=np.moveaxis(R,ax,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,ax)
        U=base&R
        assert np.all((U&S)==U)
        if one_step or np.array_equal(U,S): return U,sizes
        S=U

def flood(A,v,F):
    seen=1<<v
    while True:
        t=seen
        for w in bits(seen): t|=A[w]&F
        if t==seen: return t
        seen=t

def audit(A):
    n=len(A); V=range(n); F=(1<<n)-1
    assert flood(A,0,F)==F
    assert all(not (a>>v&1) for v,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in comb(range(6),2))
    count=0
    for H in comb(V,6):
        m=sum(1<<v for v in H)
        if sorted((A[v]&m).bit_count() for v in H)==[1,1,2,2,2,2]:
            count+=(flood(A,H[0],m)==m)
    assert count==0
    return choose(n,6)

def internal(q):
    return [sum(1<<j for j in range(5*q) if i//5==j//5 and (i-j)%5 in (1,4))
            for i in range(5*q)]

def multiply(A,qs):
    offsets=np.cumsum([0]+[5*q for q in qs]).tolist()
    masks=[((1<<(5*q))-1)<<offsets[i] for i,q in enumerate(qs)]
    return [sum(masks[w] for w in bits(A[i]))|(z<<offsets[i])
            for i,q in enumerate(qs) for z in internal(q)]

def wt(C,lens):
    ans=1
    for i,s in Counter(C).items(): ans*=choose(lens[i]+s-1,s)
    return ans

seeds=[
(290,581,394,84,808,209,1066,36,1045,18,320),
(2338,1605,394,2132,1832,209,810,36,1109,82,274,9),
(34,901,1098,20,936,1105,2468,1106,4178,3090,4772,576,1280),
(34,1925,2122,20,1960,2129,4516,8786,9298,6290,6418,9764,1600,2432),
(34,389,586,20,424,593,31908,82,32274,292,6464,9536,17728,18752,12608),
(34,389,586,20,424,593,1188,63570,1554,63780,320,12928,19072,35456,37504,25216),
(34,261,714,20,296,721,64804,97572,98514,98340,6336,9408,17600,18624,12480,832,896),
(34,773,64778,1300,7976,64529,223232,33280,63518,31890,8764,983924,17204,1001316,996196,420,288832,550976,616448,419840),
(37879842,54722693,3440970,20,3506344,54657361,16036,76038226,76103716,68672,70208,74304,74816,71744,75497856,20,16146,37748771,20,384,20,20,50462755,67125632,37748770,21102627,8405376)]
# Petersen with its first six vertices ordered along an induced hexagon.
pairs=list(comb(range(5),2))
P=tuple(sum(1<<j for j,b in enumerate(pairs) if not set(a)&set(b)) for a in pairs)
H=next(q for q in permutations(range(10),6) if all(
    bool(P[q[i]]>>q[j]&1)==((i-j)%6 in (1,5)) for i,j in comb(range(6),2)))
order=H+tuple(i for i in range(10) if i not in H)
seeds.insert(0,tuple(sum(1<<j for j,w in enumerate(order) if P[v]>>w&1) for v in order))

def investigate(A):
    n=len(A); C=list(cwr(range(n),3)); lens=[20]*n
    U,_=game(A,3,True,True)
    wins=[c for c in C if not U[c]]
    B=[a|1<<v for v,a in enumerate(A)]
    T,sizes=game(A,2)
    twoimm=all(T[c] for c in cwr(range(n),2))
    x=min(range(n),key=lambda v:(max((c.count(v) for c in wins),default=-1),
                                 sum(v in c for c in wins),v))
    hist=Counter(c.count(x) for c in wins)
    print("order",n,"2 cops evaded forever",twoimm,"two-turn winning triples",len(wins),
          "of",len(C),"least-used vertex",x,"multiplicities in winning triples",
          sorted(hist.items()),flush=True)
    return (max(hist,default=-1),not twoimm,n,sum(x in c for c in wins)),A,x,wins,T,sizes

rows=[investigate(A) for A in seeds]
best=min(rows,key=lambda a:a[0])
tight=[row for row in rows if not row[0][1]]
chosen=[best]
if tight and all(min(tight,key=lambda a:a[0])[1]!=c[1] for c in chosen):
    chosen.append(min(tight,key=lambda a:a[0]))
if seeds[-1] not in [row[1] for row in chosen]: chosen.append(rows[-1])

# A substituted class can intersect an induced P6 only in 0,1 or all
# six vertices: check that P6 has no proper module of size >1.
path=[sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6)]
assert all(any((path[v]&m) not in (0,m) for v in bits(63^m))
           for m in range(64) if 2<=m.bit_count()<=5)

for key,A,x,wins,T,sizes in chosen:
    n=len(A); F=(1<<n)-1; B=[a|1<<i for i,a in enumerate(A)]; V=range(n)
    print("AUDIT quotient",A,"exceptional class",x,"six-subsets",audit(A),flush=True)
    G=multiply(A,[4]*n)
    assert all(a&~(b|1<<j) for i,a in enumerate(G) for j,b in enumerate(G) if i!=j)
    print("expanded order",len(G),"ordered pruning pairs checked",len(G)*(len(G)-1),flush=True)
    # Independent two-turn calculation, quantifying all actual legal
    # quotient moves, including passes, rather than tensor reduction.
    declared=set(wins); safehist=Counter()
    for c in cwr(V,3):
        live=F&~(A[c[0]]|A[c[1]]|A[c[2]])
        for i,j,k in product(*(bits(B[v]) for v in c)):
            cover=A[i]|A[j]|A[k]
            for r in list(bits(live)):
                if not B[r]&~cover: live^=1<<r
            if not live: break
        assert (not live)==(c in declared)
        safehist[live.bit_count()]+=1
    print("two-turn surviving-class histogram",sorted(safehist.items()),flush=True)
    lens=[20]*n
    coeff=Counter()
    for c in wins:
        c0=tuple(i for i in c if i!=x)
        coeff[c.count(x)]+=wt(c0,lens)
    print("for class x of 5q vertices, q>=4, winning PHYSICAL placements =",
          "sum(coeff[j]*binom(5*q+j-1,j)) with coeff",dict(sorted(coeff.items())),
          "at q=4",sum(wt(c,lens) for c in wins),"of",choose(len(G)+2,3),flush=True)
    C=min(wins) if wins else None
    if C is not None:
        covermoves={}
        for r in bits(F&~(A[C[0]]|A[C[1]]|A[C[2]])):
            covermoves[r]=next(Q for Q in product(*(bits(B[c]) for c in C))
                               if not B[r]&~(A[Q[0]]|A[Q[1]]|A[Q[2]]))
        print("explicit winning profile",C,"safe starting class -> matching cop destinations",
              covermoves,flush=True)
    print("2-cop quotient FP state count sequence",sizes,
          "fixed-point starts histogram",
          sorted(Counter(int(T[c]).bit_count() for c in cwr(V,2)).items()),flush=True)
    S,three=game(A,3)
    print("3-cop quotient FP state count sequence",three,
          "expanded infinite evasion states",sum(wt(c,lens)*20*int(S[c]).bit_count() for c in cwr(V,3)),
          flush=True)
```

