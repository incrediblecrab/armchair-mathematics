```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import or_
import numpy as np
import time

# Exhaust the order-21 subcase in which each of the three outer rings is
# a module: every outside vertex sees all or none of its vertices.
# No restriction on joins between rings. The six central vertices stay free.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def comps(A,m):
    while m:
        q = s = m & -m
        while q:
            b = q & -q
            q ^= b
            a = A[b.bit_length()-1] & m & ~s
            q |= a
            s |= a
        yield s
        m ^= s

def has_p6(A):
    def go(v,allowed,left):
        u = A[v] & allowed
        if left == 1:
            return bool(u)
        rest = allowed & ~A[v] & ~(1<<v)
        return any(go(w,rest,left-1) for w in bits(u))
    return any(go(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))

def resistant(C,m):
    while m & (m-1):
        for v in bits(m):
            nv = C[v] & m
            if any(not (nv & ~C[u]) for u in bits(nv ^ (1<<v))):
                m ^= 1<<v
                break
        else:
            return True
    return False

def expand(Q,twin_centres=()):
    fibres = [[i] for i in range(6)] + [list(range(6,10)),list(range(10,15)),list(range(15,21))]
    for j,i in enumerate(twin_centres,21):
        fibres[i].append(j)
    A = [0]*sum(map(len,fibres))
    masks = [sum(1<<x for x in B) for B in fibres]
    for i,B in enumerate(fibres):
        outside = reduce(or_,(masks[j] for j in bits(Q[i])),0)
        for h,x in enumerate(B):
            A[x] = outside
            if i>=6:
                A[x] |= (1<<B[h-1]) | (1<<B[(h+1)%len(B)])
    return A

def tabs(C):
    n=len(C)
    T=[]
    for i in range(0,n,8):
        t=[0]*256
        for j in range(1,256):
            v=i+(j&-j).bit_length()-1
            t[j]=t[j&(j-1)] | (C[v] if v<n else 0)
        T.append(np.array(t,dtype=np.uint32))
    return T

def halo(W,T):
    H=np.zeros_like(W)
    for i,t in enumerate(T):
        H |= t[(W>>(8*i))&255]
    return H

def game(A,k):
    n=len(A)
    C=[a | (1<<v) for v,a in enumerate(A)]
    F=(1<<n)-1
    safe=np.full((n,)*k,F,dtype=np.uint32)
    nb=[list(bits(m)) for m in C]
    for d in range(k):
        dims=[1]*k
        dims[d]=n
        safe &= np.array([F^m for m in C],dtype=np.uint32).reshape(dims)
    T=tabs(C)
    W=safe
    first=None
    h=1
    while True:
        if first is None and np.any(W==0):
            first=h,tuple(map(int,np.argwhere(W==0)[0]))
        H=halo(W,T)
        for d in range(k):
            M=np.moveaxis(H,d,0)
            U=np.empty_like(M)
            for i in range(n):
                U[i]=np.bitwise_and.reduce(M[nb[i]],axis=0)
            H=np.moveaxis(U,0,d)
        V=H & safe
        if np.array_equal(V,W):
            return first,sum(bool(W[t]) for t in combinations_with_replacement(range(n),k))
        W=V
        h+=1

def stationary(A):
    n=len(A)
    C=[a | (1<<v) for v,a in enumerate(A)]
    F=(1<<n)-1
    pairs=list(combinations(range(n),2))
    R=np.array([F & ~(C[a]|C[b]) for a,b in pairs],dtype=np.uint32)
    safe=R[:,None] & np.array([F^m for m in C],dtype=np.uint32)[None,:]
    T=tabs(C)
    W=safe
    nb=[list(bits(m)) for m in C]
    while True:
        H=halo(W,T)
        U=np.empty_like(H)
        for i in range(n):
            U[:,i]=np.bitwise_and.reduce(H[:,nb[i]],axis=1)
        V=safe & U
        if np.array_equal(V,W):
            wins=np.all(V!=0,axis=1)
            return int(wins.sum()),[p for p,x in zip(pairs,wins) if not x][:5]
        W=V

def independent_count(A,h):
    total=0
    for B in combinations(range(len(A)),h):
        m=sum(1<<x for x in B)
        if sorted((A[x]&m).bit_count() for x in B)==[1,1]+[2]*(h-2):
            total += next(comps(A,m))==m
    return total

ring=[(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
# A P6 has no proper module of size >1. Explicitly verify that fact.
P=[sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6)]
assert all(any((P[j]&m) not in (0,m) for j in bits(63^m))
           for m in range(1,63) if m.bit_count()>1)

def quotient(rows,joins):
    Q=ring[:] + list(rows)
    for h,m in enumerate(rows,6):
        for i in bits(m):
            Q[i] |= 1<<h
    for j,(a,b) in enumerate(((6,7),(6,8),(7,8))):
        if joins>>j&1:
            Q[a] |= 1<<b
            Q[b] |= 1<<a
    return Q

row_opts=[]
for i in range(3):
    opts=[]
    for m in range(64):
        if m & ((1<<i)|(1<<(i+3))):
            continue
        Q=ring[:] + [m]
        for j in bits(m):
            Q[j]|=64
        if not has_p6(Q):
            opts.append(m)
    row_opts.append(opts)

# Dihedral symmetry inside each outer ring is independent. For a pair of
# guards it suffices to test one placement per orbit, weighted by orbit size.
blocks=[[i] for i in range(6)] + [list(range(6,10)),list(range(10,15)),list(range(15,21))]
orbits=[]
for i,B in enumerate(blocks):
    for D in blocks[i+1:]:
        orbits.append((B[0],D[0],len(B)*len(D)))
    for d in range(1,len(B)//2+1):
        orbits.append((B[0],B[d],len(B)//2 if 2*d==len(B) else len(B)))
assert sum(w for a,b,w in orbits)==210
# Similar orbit representatives for dominating triples, by their support and
# checking all possibilities *inside* multiply occupied rings.
triples=[]
seen=set()
for t in combinations(range(21),3):
    s=[]
    for B in blocks:
        inds=[i for i,v in enumerate(B) if v in t]
        if inds:
            key=min(tuple(sorted((d*x+j)%len(B) for x in inds))
                    for d in (1,-1) for j in range(len(B)))
            s.append((B[0],key))
    key=tuple(s)
    if key not in seen:
        seen.add(key)
        triples.append(t)

from itertools import product
stat=Counter()
qh=Counter()
fixedhist=Counter()
best=None
best_score=-1
start=time.monotonic()
for rows in product(*row_opts):
    for joins in range(8):
        Q=quotient(rows,joins)
        stat["after_single_row_sieve"]+=1
        if next(comps(Q,511))!=511 or has_p6(Q):
            continue
        stat["connected_P6_free"]+=1
        A=expand(Q)
        C=[a|1<<v for v,a in enumerate(A)]
        if any((C[a]|C[b]|C[c])==(1<<21)-1 for a,b,c in triples):
            continue
        stat["no_dominating_triple"]+=1
        # A quotient win by two lifts: on reaching the robber's fibre one
        # cop confines it there, while the other walks to a neighbouring fibre.
        QC=[q|1<<v for v,q in enumerate(Q)]
        if any((QC[a]|QC[b])==511 for a,b in combinations(range(9),2)):
            qh[1]+=1
        else:
            first,eternal=game(Q,2)
            assert first is not None and eternal==0
            qh[first[0]]+=1
        for a,b,_ in orbits:
            R=((1<<21)-1)&~(C[a]|C[b])
            if not any(resistant(C,m) for m in comps(A,R)):
                break
        else:
            stat["all_210_residual_tests_pass"]+=1
            first,eternal=game(A,3)
            assert first is not None and eternal==0
            stat["full_three_cop_wins"]+=1
            score,failed=stationary(A)
            fixedhist[score]+=1
            if score>best_score:
                best_score=score
                best=(rows,joins,failed,first)
print("EXHAUSTIVE21 module_subcase raw_labeled_quotients",2**15,
      "single_row_choices",list(map(len,row_opts)),"counts",dict(stat),
      "quotient_two_cop_horizons_after_no_dom_filter",sorted(qh.items()),
      "all_residual_survivors_by_number_defeating_fixed_guards",sorted(fixedhist.items()),
      "best",best_score,best,"seconds",round(time.monotonic()-start,1),flush=True)

assert best is not None
rows,joins,_,_=best
Q=quotient(rows,joins)
for n,A in [(21,expand(Q)),(24,expand(Q,(0,2,4)))]:
    C=[a|1<<v for v,a in enumerate(A)]
    F=(1<<n)-1
    dp=sum((C[a]|C[b]|C[c])==F for a,b,c in combinations(range(n),3))
    fails=sum(not any(resistant(C,m) for m in comps(A,F&~(C[a]|C[b])))
              for a,b in combinations(range(n),2))
    print("EXPLICIT",n,"outer_to_base_masks",rows,"join_bits",joins,
          "extra_false_twins",() if n==21 else (0,2,4),
          "P6_by_six_subsets",independent_count(A,6),"dominating_triples",dp,
          "residual_failed_pairs",fails,"fixed_pair_robber_wins_and_first_losses",stationary(A),
          "exact_games_one_two_three",[game(A,k) for k in (1,2,3)],flush=True)
```
