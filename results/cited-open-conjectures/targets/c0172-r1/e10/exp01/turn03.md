```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random
from time import monotonic
from pysat.solvers import Solver

rng = Random(1404003)
start = monotonic()
def subsets(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def mask(vs):
    return sum(1 << v for v in vs)
def words(k):
    z = [()]
    for _ in range(k):
        z = [p+(c,) for p in z for c in range(min(3,max(p,default=-1)+1)+1)]
    return z
def canon(p):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in p)
W = {k:words(k) for k in range(2,8)}
Windex = {k:{w:i for i,w in enumerate(ws)} for k,ws in W.items()}

def mesh(w,h):
    F = []
    for y in range(h-1):
        for x in range(w-1):
            a = y*w+x
            b,c,d = a+1,a+w+1,a+w
            F += [(a,b,c),(a,c,d)] if rng.randrange(2) else [(a,b,d),(b,c,d)]
    return F
def ann(r,k):
    # A monotone cyclic staircase, with at least two nonempty outer sectors.
    while True:
        t = [0]*r
        for _ in range(k): t[rng.randrange(r)] += 1
        if max(t)<k: break
    F = []
    j = 0
    for i,s in enumerate(t):
        for _ in range(s):
            F.append((i,r+j,r+(j+1)%k)); j = (j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(2):
        F += [(r+i,r+(i+1)%k,r+k) for i in range(k)]
    else:
        p = list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p)); F.append((p[j-1],p[j],p[(j+1)%len(p)])); p.pop(j)
        F.append(tuple(p))
    return F
disks = []
for j in range(10):
    for w,h in ((4,4),(5,3),(5,4)):
        disks.append(('mesh',(w,h,j),mesh(w,h)))
    for r,k in ((7,4),(8,5),(9,6),(8,7)):
        disks.append(('ann',(r,k,j),ann(r,k)))

def info(F):
    n = 1+max(map(max,F))
    N=[0]*n
    E=Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))
    rimadj=defaultdict(list)
    for (a,b),m in E.items():
        N[a]|=1<<b; N[b]|=1<<a
        if m==1: rimadj[a].append(b); rimadj[b].append(a)
    assert n-len(E)+len(F)==1 and set(E.values())=={1,2}
    assert all(len(z)==2 for z in rimadj.values())
    rim=[min(rimadj)]
    prev=-1
    while True:
        v=next(x for x in rimadj[rim[-1]] if x!=prev)
        if v==rim[0]: break
        prev=rim[-1]; rim.append(v)
    assert len(rim)==len(rimadj)
    return n,N,rim,[mask(f) for f in F]

def lit(v,c): return 4*v+c+1
def variables(n):
    for v in range(n):
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2):
            yield [-lit(v,c),-lit(v,d)]
def demand(neighbors):
    S=list(neighbors)
    if S:
        for bad in combinations(range(4),min(3,len(S))-1):
            yield [lit(w,c) for w in S for c in range(4) if c not in bad]

def halves(idx,k,F,data):
    n,N,rim,fm=data
    nr=len(rim)
    if k>=nr: return []
    paths = []
    for t in range(nr):
        path=tuple(rim[(t+i)%nr] for i in range(k))
        if all(not (N[path[i]]>>path[j]&1) for i in range(k) for j in range(i+2,k)):
            paths.append(path)
    rng.shuffle(paths)
    if not paths: return []
    rimedges=[mask((v,rim[(i+1)%nr])) for i,v in enumerate(rim)]
    choices=[]
    for path in paths[:2]:
        P=mask(path); allowed=((1<<n)-1)^P
        level={1<<i for i in subsets(allowed)}
        for size in range(1,8):
            nxt=set()
            for a in sorted(level):
                bd=0
                for v in subsets(a): bd |= N[v]
                bd &= ~a
                if size<7:
                    nxt.update(a|(1<<v) for v in subsets(bd & allowed))
                share=bd & P
                if share.bit_count()<3: continue
                touched=0
                M=[]
                for i,f in enumerate(fm):
                    if not f&a:
                        touched |= f; M.append(i)
                if allowed & ~(a|touched): continue
                r=any((a&e)==e for e in rimedges)
                cov=mask(j for j,v in enumerate(path) if touched>>v&1)
                port=mask(j for j,v in enumerate(path) if share>>v&1)
                low=sum(N[v].bit_count()<=4 for v in subsets(a))
                choices.append((path,a,tuple(M),r,cov,port,low))
            level=nxt
    # Keep both rim-edge and non-rim-edge halves, and multiple coverage patterns.
    rng.shuffle(choices)
    choices.sort(key=lambda t:(-t[5].bit_count(),-t[6]))
    out=[]; seen=Counter()
    for c in choices:
        key=(c[3],c[4],c[5],c[1].bit_count())
        if seen[key]>=1: continue
        seen[key]+=1; out.append(c)
        if len(out)==16: break
    return out

def half_table(n,N,F,half):
    P,a,M,r,cov,port,_=half
    edges={tuple(sorted(e)) for i in M for e in combinations(F[i],2)}
    sw=4*n+1
    H=U=0
    with Solver(name='g3',bootstrap_with=variables(n)) as s:
        for v,w in edges:
            for c in range(4): s.add_clause([-lit(v,c),-lit(w,c)])
        for v in subsets(a):
            for cl in demand(subsets(N[v])): s.add_clause([-sw]+cl)
        pi={v:i for i,v in enumerate(P)}
        unequal=[(pi[v],pi[w]) for v,w in edges if v in pi and w in pi]
        for j,word in enumerate(W[len(P)]):
            if any(word[x]==word[y] for x,y in unequal): continue
            row=[lit(v,c) for v,c in zip(P,word)]
            if s.solve(assumptions=row+[sw]):
                U |= 1<<j; H |= 1<<j
            elif s.solve(assumptions=row+[-sw]):
                H |= 1<<j
    return H,U

library=defaultdict(dict)
raw=Counter()
done=0
for idx,(_,_,F) in enumerate(disks):
    if monotonic()-start>145: break
    data=info(F); n,N=data[:2]
    for k in range(4,8):
        for half in halves(idx,k,F,data):
            P,a,M,r,cov,port,_=half
            H,U=half_table(n,N,F,half)
            sig=(r,cov,port,H,U)
            if sig not in library[k]: library[k][sig]=[(idx,P,a,M),0]
            library[k][sig][1]+=1; raw[k]+=1
    done+=1

@lru_cache(maxsize=16384)
def project(k,which,table):
    slots=tuple(subsets(which))
    if len(slots)==k: return table
    remap=projmap(k,which)
    proj=0
    for w in subsets(table): proj |= 1<<remap[w]
    return proj
@lru_cache(None)
def projmap(k,which):
    slots=tuple(subsets(which))
    return [Windex[len(slots)][canon(w[i] for i in slots)] for w in W[k]]

def rebuild(left,right):
    di,P,a,M=left
    dj,Q,b,L=right
    F=list(disks[di][2]); G=disks[dj][2]
    n=1+max(map(max,F)); m=1+max(map(max,G))
    lookup=dict(zip(Q,P))
    for v in range(m):
        if v not in lookup: lookup[v]=n; n+=1
    masklist=list(M)+[len(F)+i for i in L]
    F+= [tuple(lookup[v] for v in f) for f in G]
    n,N,rim,fm=info(F)
    U=a|mask(lookup[v] for v in subsets(b))
    assert masklist==[i for i,f in enumerate(fm) if not f&U]
    T=0
    adj=[set(subsets(t)) for t in N]
    for i in masklist:
        T|=fm[i]; x=len(adj); adj.append(set(F[i]))
        for v in F[i]: adj[v].add(x)
    assert T==((1<<n)-1)^U
    with Solver(name='g3',bootstrap_with=variables(len(adj))) as sol:
        for S in adj:
            for cl in demand(S): sol.add_clause(cl)
        sat=sol.solve()
        colors=None
        if sat:
            model=set(sol.get_model())
            colors=[next(c for c in range(4) if lit(v,c) in model) for v in range(len(adj))]
            assert all(len({colors[w] for w in S})>=min(3,len(S)) for S in adj)
    return dict(F=F,M=masklist,A=list(subsets(a)),B=[lookup[v] for v in subsets(b)],
                seam=P,original_sat=sat,witness=colors and ''.join(map(str,colors)))

print('DISKS',done,'HALVES',dict(raw),'TYPES',{k:len(z) for k,z in library.items()},flush=True)
mins={}
for k in sorted(library):
    lib=library[k]
    items=list(lib.items())
    # If compression is poor, keep the 420 most restrictive distinct types.
    items.sort(key=lambda kv:(Fraction(kv[0][4].bit_count(),max(1,kv[0][3].bit_count())),
                              -kv[0][2].bit_count(),kv[0][1],kv[0][0]))
    items=items[:420]
    counts=Counter(); shared_hist=Counter()
    for i,((r,c,p,h,u),(left,nl)) in enumerate(items):
        for (s,d,q,g,v),(right,nr) in items[i:]:
            shared=p&q
            if not(r or s) or (c|d)!=(1<<k)-1 or shared.bit_count()<3: continue
            total=(nl*nr if left!=right else nl*(nl+1)//2)
            H=h&g; X=u&g; Y=v&h; J=u&v
            if not J:
                print('EMPTY',k,left,right,'single',bool(X),bool(Y),rebuild(left,right),flush=True)
                raise SystemExit
            nh,nx,ny,nj=(t.bit_count() for t in (H,X,Y,J))
            counts['type_pairs']+=1; counts['pairs']+=total
            counts['rows']+=nh*total; counts['joint']+=nj*total
            shared_hist[shared.bit_count()]+=total
            loss=bool(X^J) and bool(Y^J)
            if loss: counts['two_sided']+=total
            common=project(k,shared,X)&project(k,shared,Y)
            kept=project(k,shared,J)
            if common!=kept: counts['missed_shared']+=total
            metrics=[('joint/all',nj,nh)]
            if loss: metrics.append(('joint/smaller',nj,min(nx,ny)))
            if common!=kept: metrics.append(('joint_shared/common_shared',kept.bit_count(),common.bit_count()))
            for title,num,den in metrics:
                if title not in mins or num*mins[title][1]<den*mins[title][0]:
                    mins[title]=(num,den,left,right,(nh,nx,ny,nj),tuple(subsets(shared)),common.bit_count(),kept.bit_count())
    print('K',k,'TYPES_USED',len(items),dict(counts),'SHARED',dict(shared_hist),flush=True)
for t,(a,b,left,right,sizes,S,common,kept) in mins.items():
    print('MIN',t,str(Fraction(a,b)),'H,X,Y,J',sizes,'shared slots',S,'common,kept',common,kept,
          'half_ids',left,right,'original',rebuild(left,right))
```
