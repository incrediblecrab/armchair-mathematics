```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,rest,k):
        if k==6: return True
        tail=rest&~A[v]&~(1<<v)
        return any(go(w,tail,k+1) for w in bits(A[v]&rest))
    f=(1<<len(A))-1
    return any(go(i,f^(1<<i),1) for i in range(len(A)))

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
rows=tuple(m for m in range(1,64) if not p6(add(C,m)))
P=tuple(m for m in rows if m.bit_count()==2)
big=tuple(m for m in rows if m not in P)
@lru_cache(None)
def opt(x,y):
    return sum(1<<e for e in (0,1) if not p6(add(add(C,x),y|(e<<6))))
assert all(opt(x,x)==3 for x in rows)
sym=[{m:sum(1<<((s*i+b)%6) for i in bits(m)) for m in rows}
     for s in (-1,1) for b in range(6)]

# Independently verify the mandatory traces 21 and 42, without any
# assumption about order, degree, internal multiplicities or other anchors.
# Starting on the even cycle vertices, mark the actual robber if it has
# a two-neighbor trace. All such traces are equivalent by symmetry.
def marked_kernel():
    H=add(C,10); h=len(H); r0=h-1
    rr=[m for m in range(1,1<<h) if m&63 and not p6(add(H,m))]
    F=list(H)+rr[:]
    for j,m in enumerate(rr,h):
        for i in bits(m): F[i]|=1<<j
    B=[m|1<<i for i,m in enumerate(F)]
    # Only a P6 using both new vertices need be checked. Catalog by the
    # induced four-anchor pattern, rather than recognizing millions of paths.
    pair=list(combinations(range(6),2))
    q4=tuple(combinations(range(4),2)); bad={}
    for t in permutations(range(6)):
        es={tuple(sorted(e)) for e in zip(t,t[1:])}
        if (4,5) not in es: continue
        f=sum(1<<j for j,e in enumerate(q4) if e in es)
        x=sum(1<<i for i in range(4) if (i,4) in es)
        y=sum(1<<i for i in range(4) if (i,5) in es)
        bad.setdefault(f,[0]*16)[x]|=1<<y
    dis=[0]*len(rr)
    for I in combinations(range(h),4):
        f=sum(1<<j for j,(a,b) in enumerate(q4) if H[I[a]]>>I[b]&1)
        if f not in bad: continue
        pr=[sum(((m>>v)&1)<<j for j,v in enumerate(I)) for m in rr]
        groups=[0]*16
        for j,z in enumerate(pr): groups[z]|=1<<j
        forbidden=[sum(groups[z] for z in bits(m)) for m in bad[f]]
        for j,z in enumerate(pr): dis[j]|=forbidden[z]
    for j,m in enumerate(dis): B[h+j]|=(((1<<len(rr))-1)&~m)<<h
    T=list(combinations_with_replacement(range(h),3)); idx={c:i for i,c in enumerate(T)}
    near=[list(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[{idx[tuple(sorted(t))] for t in product(*(near[v] for v in c))} for c in T]
    full=(1<<len(B))-1
    S=[full&~(B[a]|B[b]|B[c]) for a,b,c in T]
    depth=0; target=idx[0,2,4]
    while S[target]>>r0&1:
        image=[]
        for s in S:
            z=0
            for i in bits(s): z|=B[i]
            image.append(z)
        old=S; S=old[:]
        for i,ds in enumerate(M):
            for j in ds: S[i]&=image[j]
        assert old!=S, "marked robber survives; parity inference not certified"
        depth+=1
    print("C6 alternating start, marked trace 10 eliminated at round",depth,
          "possible external rows relative to the 7 marks",len(rr),flush=True)
marked_kernel()

# Generate all multiplicities of rows of size >=3, with 21 and 42
# already required. One unit of slack pays for each incidence beyond two.
def extras(start,slack,left):
    yield ()
    if left:
        for i in range(start,len(big)):
            x=big[i]; cost=x.bit_count()-2
            if cost<=slack:
                for t in extras(i,slack-cost,left-1): yield (x,)+t

def deficits(total,k=6):
    if k==1:
        yield (total,)
    else:
        for v in range(total+1):
            for t in deficits(total-v,k-1): yield (v,)+t

# The nine pair multiplicities give a weighted triangular prism on the
# anchor vertices. For a fixed degree sequence there are only THREE
# free coordinates (opposite edges). Memoize its exact integer solutions.
@lru_cache(maxsize=16384)
def pair_counts(deg):
    out=[]
    for a,b,c in product(*(range(1+min(deg[i],deg[i+3])) for i in range(3))):
        x0,x1,x2,x3,x4,x5=(v-w for v,w in zip(deg,(a,b,c,a,b,c)))
        z=(x0+x2-x4,x1+x5-x3,x0+x4-x2,x2+x4-x0,x1+x3-x5,x3+x5-x1)
        if min(z)<0 or any(v%2 for v in z): continue
        # Masks 5=02,9=03,10=13,17=04,18=14,20=24,34=15,36=25,40=35.
        out.append((z[0]//2,a,z[4]//2,z[2]//2,b,z[3]//2,z[1]//2,c,z[5]//2))
    return out

@lru_cache(maxsize=16000)
def skeleton(types):
    h=C
    for m in types: h=add(h,m)
    F=list(h); B=list(h)
    for ia,ib in combinations(range(len(types)),2):
        a,b=6+ia,6+ib; o=opt(types[ia],types[ib])
        assert o
        if o==2: F[a]|=1<<b; F[b]|=1<<a
        if o&2: B[a]|=1<<b; B[b]|=1<<a
    return tuple(F),tuple(B)

def partial_kernel(F,B,take):
    n=len(F); full=(1<<n)-1
    safe=np.array([full&~z for z in take],dtype=np.uint32)
    S=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
    if not S.all(): return 0
    M=[list(bits(z|1<<i)) for i,z in enumerate(F)]
    tabs=[]
    for base in range(0,n,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            tab[z]=tab[z^b]|((B[i]|1<<i) if i<n else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    for rd in range(1,10000):
        U=tabs[0][S&255]
        for j,t in enumerate(tabs[1:],1): U|=t[(S>>(8*j))&255]
        for j in range(3):
            X=U.swapaxes(0,j)
            U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
        T=S&U
        if not T.all(): return rd
        if np.array_equal(T,S): return -1
        S=T
    raise AssertionError

def census(n,d,budget):
    start=monotonic(); deadline=start+budget
    slack=6*(d-2)-2*(n-6)
    ledger=Counter(); digest=sha256(); examples=[]; nh=0; unw=0
    geo=[tuple(P.index(g[x]) for x in P) for g in sym]
    @lru_cache(maxsize=14000)
    def evaltype(types,single,sat):
        F,B=skeleton(types); h=len(F); full=(1<<h)-1
        B=tuple(F[i] if sat>>i&1 else (m&~sat)|F[i] for i,m in enumerate(B))
        take=tuple(m|((1<<i) if single>>i&1 else 0) for i,m in enumerate(F))
        return partial_kernel(F,B,take)
    heavy=[]
    if slack>=2:
        for t in extras(0,slack-2,n-8):
            t=tuple(sorted((21,42)+t))
            proj=[tuple(sorted(g[x] for x in t)) for g in sym]
            if t==min(proj):
                heavy.append((t,[i for i,s in enumerate(proj) if s==t]))
    print("n,d,slack,heavy orbits",n,d,slack,len(heavy),flush=True)
    for t,stab in heavy:
        if monotonic()>deadline: break
        nh+=1
        cap=tuple(d-2-sum(m>>i&1 for m in t) for i in range(6))
        left=n-6-len(t)
        if min(cap)<0 or left<0: continue
        unused=sum(cap)-2*left
        if unused<0: continue
        mult=Counter(t)
        # Vectorize the forced-degree filter for the nine pair coordinates.
        T=P+tuple(sorted(mult))
        base=np.array([m.bit_count()+sum(v for y,v in mult.items() if opt(m,y)==2) for m in T])
        mat=np.array([[int(opt(x,y)==2) for x in T] for y in P])
        for z in deficits(unused):
            deg=tuple(a-b for a,b in zip(cap,z))
            if min(deg)<0: continue
            qs=pair_counts(deg)
            if not qs: continue
            Q=np.asarray(qs,dtype=np.int16)
            assert all(sum(q)==left for q in qs)
            force=base+Q@mat
            over=((force[:,:9]>d)&(Q>0)).any(axis=1)|(force[:,9:]>d).any(axis=1)
            for iq,q in enumerate(qs):
                if any(tuple(q[j] for j in geo[k])<q for k in stab): continue
                unw+=1
                if over[iq]:
                    ledger['forced degree']+=1
                    continue
                types=tuple(x for x,v in zip(P,q) if v)+tuple(sorted(mult))
                weights=(1,)*6+tuple(v for v in q if v)+tuple(mult[x] for x in sorted(mult))
                F,B=skeleton(types)
                loads=tuple(d-z[i] for i in range(6))+tuple(
                    int(force[iq,j]) for j in range(len(T)) if j>=9 or q[j])
                if unw%1009==0:
                    assert loads==tuple(sum(weights[j] for j in bits(f)) for f in F)
                sat=sum(1<<i for i,v in enumerate(loads) if v==d)
                single=sum(1<<i for i,v in enumerate(weights) if v==1)
                # With h parked, a component in the possible graph of
                # G-N_forced[h] that contains a forced nonneighbor must
                # have at least ten vertices in a minimum counterexample.
                rejected=False
                for i in range(6):
                    rem=((1<<len(F))-1)&~(F[i]|1<<i)
                    while rem:
                        reach=fr=rem&-rem
                        while fr:
                            nb=0
                            for j in bits(fr):
                                nb|=F[j] if sat>>j&1 else (B[j]&~sat)|F[j]
                            fr=nb&rem&~reach; reach|=fr
                        if sum(weights[j] for j in bits(reach))<10:
                            rejected=True; break
                        rem&=~reach
                    if rejected: break
                if rejected:
                    ledger['small component (minimum only)']+=1
                    continue
                rd=evaltype(types,single,sat)
                ledger['guard '+str(rd) if rd>=0 else 'open']+=1
                if rd<0 and len(examples)<4: examples.append((t,q))
        digest.update(repr((t,unw,sorted(ledger.items()))).encode())
        if nh%500==0:
            print("progress",n,d,nh,unw,dict(ledger),round(monotonic()-start,1),flush=True)
    print("C6 incidence census",n,d,"completed heavy orbits",nh,"of",len(heavy),
          "full multiset orbits tested",unw,"ledger",dict(ledger),"open examples",examples,
          "digest",digest.hexdigest(),"seconds",round(monotonic()-start,2),flush=True)
    return nh==len(heavy)

for n,d in ((24,8),(23,8),(22,8),(24,9)):
    census(n,d,140 if (n,d)==(24,9) else 25)
```
