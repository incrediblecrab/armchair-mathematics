```python
from collections import Counter
from itertools import combinations
from math import comb

# Test n > 80 without a modulus cutoff. A winning H requires some
# non-involutory shift h with |D intersect (D+h)| >= 8: otherwise the
# largest k-1 pair weights sum to at most 255+(k-2)*127.
T = 1024
Ks = (4, 6, 8)
stats = Counter()
peaks = {}
unresolved = []
sample = {}

# With t=ord(h)>10, D consists of at most two h-paths. The quotient by
# <h> has size g<=2 since D contains four consecutive residues. Write
# D=[0,a)h union (v+[0,10-a)h), gv=b*h. The coordinates on D+D-D
# differ by p*v+q*h, |p|<=3, |q|<=27. Record every such equality.
def signature(t, g, b):
    return tuple(tuple(z for z in ((j*b) % t, (j*b) % t - t) if abs(z) <= 27)
                 for j in range(1, 3//g+1))

reps = {}
for g in (1, 2):
    for t in range(81//g if g==1 else 41, 169):
        for b in range(t):
            reps.setdefault((g, signature(t,g,b)), (t,b))

# For t>162: if j*b+c=u*t, 1<=j<=3/g, |c|<=27, another relation
# i*b+e=0 mod t requires j*e-i*c=0 since its magnitude is <=162.
# It then holds exactly when j divides i*u. Replacing t by a number
# in [163,168] congruent mod 6 preserves this entire signature.
# Check every formal large-order signature, including the no-relation case.
for g in (1,2):
    js = range(1,3//g+1)
    assert (g, tuple(() for _ in js)) in reps
    for j in js:
        for c in range(-27,28):
            for u in range(j+1):
                for t0 in range(163,169):
                    if (u*t0-c) % j:
                        continue
                    b0 = ((u*t0-c)//j) % t0
                    sig = tuple(tuple([-i*c//j]) if
                                (i*u)%j==0 and (i*c)%j==0 and abs(i*c)<=27*j
                                else () for i in js)
                    assert signature(t0,g,b0)==sig and (g,sig) in reps
print("large-order signatures by quotient size:",
      Counter(g for g,s in reps), flush=True)

def test(t,g,b,D,kind,label):
    def plus(x,y):
        p=x//t+y//t
        return (p%g)*t+(x%t+y%t+(p//g)*b)%t
    def minus(x,y):
        p=x//t-y//t
        return (p%g)*t+(x%t-y%t+(p//g)*b)%t

    if len(D)!=10:
        return
    stats[kind,"ten distinct"]+=1
    dif=Counter(minus(x,y) for x in D for y in D)
    def correct_runs(s):
        lengths=[]
        for x in D:
            if minus(x,s) in D:
                continue
            j=0
            while x in D:
                j+=1
                x=plus(x,s)
            lengths.append(j)
        return sorted(lengths)==[1,2,3,4]
    # The natural step must have this profile in the model. Allowing a
    # non-generating step here only enlarges the search.
    if not any(m==6 and correct_runs(s) for s,m in dif.items()):
        return
    stats[kind,"run profile"]+=1
    del dif[0]
    maximum=max(dif.values())
    stats[kind,"max overlap",maximum]+=1
    if maximum>8:
        unresolved.append(("overlap >8",kind,label,sorted(D),maximum))
        return
    w={s:(1<<m)-1 for s,m in dif.items()}
    ranked=sorted(w,key=w.get,reverse=True)
    prefix=[0]
    for s in ranked:
        prefix.append(prefix[-1]+w[s])
    hosts={s:sum(1<<plus(x,s) for x in D) for s in [0]+ranked}
    for k in Ks:
        r=k//2
        if prefix[k-1] < T*(r-1)//2:
            continue
        stats[kind,k,"row screen"]+=1
        need=T*comb(r,2)
        # With weights <=255, the pair bound allows at most r-1 missing
        # edges for these k. Hence some vertex is adjacent to all others.
        assert comb(k,2)-(need+254)//255 <= r-1
        # Translate such a vertex to 0. Now all k shifts lie in D-D,
        # and all eligible omissions lie in the modelled set D+D-D.
        rootneed=need-comb(k-1,2)*255
        def choices(start,q,total,h):
            if q==0:
                yield h
                return
            for i in range(start,len(ranked)-q+1):
                if total+prefix[i+q]-prefix[i]<rootneed:
                    break
                x=ranked[i]
                yield from choices(i+1,q-1,total+w[x],h+(x,))
        for H in choices(0,k-1,0,(0,)):
            pair=sum(w.get(minus(x,y),0) for x,y in combinations(H,2))
            if pair<need:
                continue
            H=tuple(sorted(H))
            if any(tuple(sorted(minus(y,x) for y in H))<H
                   for x in H if x and all(x==y or minus(y,x) in w for y in H)):
                continue
            stats[kind,k,"pair screen"]+=1
            intersections=[(1<<(g*t))-1]
            E=1
            for h in H:
                size=len(intersections)
                for i in range(size):
                    z=intersections[i]&hosts[h]
                    intersections.append(z)
                    j=i.bit_count()+1
                    if j>=r:
                        E+=(-1)**(j-r)*comb(j-1,r-1)*((1<<z.bit_count())-1)
            assert 0<=E-1<=pair//comb(r,2)
            if E>peaks.get((kind,k),0):
                peaks[kind,k]=E
                sample[kind,k]=(label,tuple(sorted(D)),H,pair)
            if E>=1025:
                unresolved.append(("matching needed",kind,label,sorted(D),H,E))

for (g,sig),(t,b) in reps.items():
    for a in range(5,10):
        D=set(range(a))
        if g==1:
            D.update((b+i)%t for i in range(10-a))
        else:
            D.update(t+i for i in range(10-a))
        test(t,g,b,D,"paths",(t,g,b,a))

# If ord(h)<=10 and n>80, the run of four touches four distinct
# cosets. At most two h-paths are partial, so at least two cosets are
# full. With non-involutory h this forces order 3 or 4 and exactly
# four occupied cosets. Normalize the run of four to 0,1,2,3.
# Writing L=n/ord(h), the four columns are 0..3 and L>=21. All
# coordinates in D+D-D have column in [-3,6], so L=31 preserves
# every coincidence in D+D-D, regardless of the actual L.
for o in (3,4):
    L=31
    for extra in combinations([j*L+i for j in range(1,o) for i in range(4)],6):
        D=set(range(4))|set(extra)
        test(o*L,1,0,D,"strips",(o,L,extra))

for kind in ("paths","strips"):
    print(kind,"ten distinct",stats[kind,"ten distinct"],
          "required runs",stats[kind,"run profile"],
          "max-overlap histogram",{m:stats[kind,"max overlap",m]
                                   for m in range(11) if stats[kind,"max overlap",m]})
    for k in Ks:
        print(kind,k,"models passing row screen",stats[kind,k,"row screen"],
              "choices passing pair screen",stats[kind,k,"pair screen"],
              "peak eligible among these",peaks.get((kind,k)),
              "example (model,D,H,pair sum)",sample.get((kind,k)))
print("unresolved:",len(unresolved),unresolved[:5])
```
