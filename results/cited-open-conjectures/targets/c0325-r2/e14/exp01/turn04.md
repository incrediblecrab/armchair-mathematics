```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import zlib, base64

# Points are line labels in the primal. Store just projective flats of size >=3.
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
def bits(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x-=v
def flats(n,T):
    seen={p for t in T for p in combinations(bits(t),2)}
    return tuple(T)+tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2) if (i,j) not in seen)
def matchings(F,i=0,used=0):
    yield ()
    for j in range(i,len(F)):
        f=F[j]
        if not used&f:
            for tail in matchings(F,j+1,used|f):
                yield (f,)+tail
def canon(n,T,colors=()):
    T=tuple(T)
    E=frozenset(T)
    incident=[[t for t in T if t>>i&1] for i in range(n)]
    def twin(i,j):
        d=(1<<i)|(1<<j)
        return all(t&(1<<j) or (t^d) in E for t in incident[i]) and all(
            t&(1<<i) or (t^d) in E for t in incident[j])
    def search(groups):
        while True:
            new=[]
            for g in groups:
                buckets={}
                for i in bits(g):
                    sig=tuple(sorted(tuple((t&a).bit_count() for a in groups) for t in incident[i]))
                    buckets[sig]=buckets.get(sig,0)|(1<<i)
                new.extend(buckets[s] for s in sorted(buckets))
            if len(new)==len(groups): break
            groups=new
        cand=[(g.bit_count(),k) for k,g in enumerate(groups) if g.bit_count()>1]
        if not cand:
            v=[g.bit_length()-1 for g in groups]
            return tuple(sorted(sum(((t>>i)&1)<<j for j,i in enumerate(v)) for t in T))
        _,k=min(cand)
        g=groups[k]
        seen=[]
        ans=None
        for i in bits(g):
            if any(twin(i,j) for j in seen): continue
            seen.append(i)
            f=1<<i
            z=search(groups[:k]+[f,g^f]+groups[k+1:])
            if ans is None or z<ans: ans=z
        return ans
    return search(list(colors) if colors else [(1<<n)-1])
def extend(T,n,F,M):
    A=set(T)
    for f in M:
        A.discard(f)
        A.add(f|(1<<n))
    return A
@lru_cache(None)
def projective(n):
    if n==2: return ((),)
    ans=set()
    for T in projective(n-1):
        F=flats(n-1,T)
        for M in matchings(F):
            ans.add(canon(n,extend(T,n-1,F,M)))
    return tuple(sorted(ans))
def mel(n,T):
    # All actual subfamilies, pencil exempt; size 0,1,2 also exempt.
    for s in range(1<<n):
        m=s.bit_count()
        if m<=2: continue
        if any(s&t==s for t in T): continue
        # C(m,2) is the default value for a simple arrangement.
        # A k-fold flat replaces C(k,2) doubles by one term 3-k.
        M=m*(m-1)//2
        for t in T:
            k=(s&t).bit_count()
            if k>=3: M+=3-k-k*(k-1)//2
        if M<3: return False
    return True
def redkeys():
    n=8; h=1<<n
    ans=set()
    for T in projective(n):
        F=flats(n,T)
        if max(f.bit_count() for f in F)>7: continue
        if not mel(n,T): continue
        for M in matchings(F):
            A=extend(T,n,F,M)
            # h is the final (separately colored) label.
            ans.add(canon(n+1,A,[(1<<n)-1,h]))
    return sorted(ans)
def decode(T,n=8):
    h=1<<n
    A=flats(n+1,T)
    D=tuple(sorted((f^h for f in A if f&h)))
    F=tuple(sorted((f for f in A if not f&h)))
    return D,F
def red11(D,F):
    d=tuple(sorted(map(int.bit_count,D),reverse=True))
    f=tuple(sorted(map(int.bit_count,F),reverse=True))
    return (d, f) in {
        ((6,2),(2,)*12),
        ((6,1,1),(3,)+(2,)*10),
        ((6,1,1),(2,)*13),
        ((3,1,1,1,1,1),(6,)+(2,)*10),
        ((2,2,2,1,1),(5,4)+(2,)*9),
        ((2,2,1,1,1,1),(6,)+(2,)*11),
        ((2,1,1,1,1,1,1),(6,3)+(2,)*9),
        ((2,1,1,1,1,1,1),(6,)+(2,)*12)}
def witness_groups(F,b):
    # Every finite red flat lies on one blue; two flats on that blue
    # use disjoint red labels. Introduce blue labels in first-use order.
    F=tuple(sorted(F,key=lambda f:(-f.bit_count(),f)))
    def rec(i,groups,U):
        if len(groups)+len(F)-i<b: return
        if i==len(F):
            yield tuple(tuple(g) for g in groups)
            return
        f=F[i]
        for j,u in enumerate(U):
            if f&u: continue
            yield from rec(i+1,groups[:j]+[groups[j]+[f]]+groups[j+1:],U[:j]+[u|f]+U[j+1:])
        if len(groups)<b: yield from rec(i+1,groups+[[f]],U+[f])
    yield from rec(0,[],[])
'''
exec(src)
print("unmarked projective linear spaces, including pencils",
      [(n,len(projective(n))) for n in range(2,9)],flush=True)
keys=redkeys()
print("distinguished h extensions, red nonpencil and subfamily Melchior",len(keys),flush=True)
from itertools import permutations, product
def autmaps(D,F):
    # An automorphism preserves the partition into direction classes.
    ds=set(D); fs=set(F)
    def rec(i,rem,v):
        if i==len(D):
            images={f:sum(1<<v[k] for k in bits(f)) for f in F}
            if all(g in fs for g in images.values()):
                yield images
            return
        d=D[i]
        for e in rem:
            if d.bit_count()!=e.bit_count(): continue
            for p in permutations(bits(e)):
                w=v.copy()
                w.update(zip(bits(d),p))
                yield from rec(i+1,rem-{e},w)
    return list(rec(0,ds,{}))
out=[]
for T in keys:
    D,F=decode(T)
    if not red11(D,F) or not mel(9,T): continue
    G=autmaps(D,F)
    found=set()
    for H in witness_groups(F,11):
        # A blue covering all 8 red labels cannot itself participate in
        # a finite blue crossing unless its uncovered set admits a red witness.
        # Do not impose that stronger condition: unsafety refers to opposite crossings.
        grouped=[g for g in H if len(g)>1]
        key=min(tuple(sorted(tuple(sorted(p[f] for f in g)) for g in grouped)) for p in G)
        found.add(key)
    out.append((T,len(G),len(found)))
print("b=11 red+h skeletons, automorphisms, witness-assignment orbits",out,flush=True)
print("total b=11 red skeletons",len(out),"partially decorated diagrams",sum(x[2] for x in out))
```
