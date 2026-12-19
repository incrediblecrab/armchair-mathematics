```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

t0 = time.monotonic()
def elapsed():
    return round(time.monotonic()-t0, 2)

def canon(E, maps=False):
    n = 1+max(map(max,E))
    A = [[0]*n for _ in range(n)]
    for a,b in E:
        A[a][b] += 1
        A[b][a] += 1
    best, fs = None, []
    def visit(cells):
        nonlocal best, fs
        while True:
            out = []
            for cell in cells:
                bins = {}
                for v in cell:
                    key = (A[v][v],)+tuple(sum(A[v][w] for w in s) for s in cells)
                    bins.setdefault(key,[]).append(v)
                out.extend(bins[k] for k in sorted(bins))
            if len(cells)==len(out):
                break
            cells = out
        choices = [(len(s),i) for i,s in enumerate(cells) if len(s)>1]
        if choices:
            _,i = min(choices)
            for v in cells[i]:
                visit(cells[:i]+[[v],[w for w in cells[i] if w!=v]]+cells[i+1:])
        else:
            f = {s[0]:i for i,s in enumerate(cells)}
            code = tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in E))
            if best is None or code<best:
                best,fs = code,[f]
            elif maps and code==best:
                fs.append(f)
    visit([list(range(n))])
    return (best,fs) if maps else best

def successors(kernels):
    found = set()
    for E in kernels:
        x = 1+max(map(max,E))
        y = x+1
        for i,(a,b) in enumerate(E):
            T = E[:i]+E[i+1:]
            found.add(canon(T+((a,x),(x,b),(x,y),(y,y))))
            found.add(canon(T+((a,x),(x,y),(x,y),(y,b))))
            for j in range(i+1,len(E)):
                c,d = E[j]
                T = E[:i]+E[i+1:j]+E[j+1:]
                found.add(canon(T+((a,x),(x,b),(c,y),(y,d),(x,y))))
    return sorted(found)

def generate(limit):
    yield 5,tuple((i,(i+1)%5) for i in range(5)),tuple(range(5))
    kernels = sorted({canon(((0,1),)*3),canon(((0,0),(0,1),(1,1)))})
    for n in range(2,limit-4,2):
        for E in kernels:
            code,aut = canon(E,True)
            assert code==E
            seen = set()
            for extra in it.combinations_with_replacement(range(len(E)),5):
                L = [0]*len(E)
                for i in extra:
                    L[i]+=1
                if any((u==v and L[i]<2) or
                       (i and E[i-1]==E[i] and (L[i]<L[i-1] or L[i]==0))
                       for i,(u,v) in enumerate(E)):
                    continue
                key = tuple((u,v,l) for (u,v),l in zip(E,L))
                if key in seen:
                    continue
                for f in aut:
                    seen.add(tuple(sorted((min(f[u],f[v]),max(f[u],f[v]),l)
                                          for u,v,l in key)))
                h,edges = n,[]
                for (u,v),l in zip(E,L):
                    path = [u]+list(range(h,h+l))+[v]
                    h+=l
                    edges.extend(zip(path,path[1:]))
                yield h,tuple(edges),tuple(range(n,h))
        if n+2<=limit-5:
            kernels=successors(kernels)

def adj(n,E):
    A=[[] for _ in range(n)]
    for a,b in E:
        A[a].append(b)
        A[b].append(a)
    return A

perms=list(it.permutations(range(5)))
pairs=list(it.permutations(range(4),2))
pd={ab:i for i,ab in enumerate(pairs)}
wt=12**np.arange(5,dtype=np.int32)
digits=np.arange(12**5,dtype=np.int32)[:,None]//wt%12
least=np.arange(12**5,dtype=np.int32)
for g in it.permutations(range(4)):
    lut=np.array([pd[g[a],g[b]] for a,b in pairs],dtype=np.int32)
    np.minimum(least,lut[digits]@wt,out=least)
reps=np.unique(least)
orbit=np.searchsorted(reps,least).astype(np.int16)
D=digits[reps]
K=len(D)
assert K==10376
swap=np.array([pd[b,a] for a,b in pairs],dtype=np.int32)
reverse=np.stack([orbit[swap[D[:,p]]@wt] for p in perms])
allow=np.array([[pd[a,x] for x in range(4) if x not in (a,f)]
                for a,f in pairs],dtype=np.int32)
expand=np.stack([orbit[allow[D,bits]@wt] for bits in it.product(range(2),repeat=5)],axis=1)
w5=wt.tolist()

def signature(cap):
    n,E,T=cap
    A=adj(n,E)
    assert sorted(T)==[v for v in range(n) if len(A[v])==2]
    assert all(len(s) in (2,3) and len(set(s))==len(s) and v not in s
               for v,s in enumerate(A))
    order,placed=[],set()
    while len(order)<n:
        v=max(set(range(n))-placed,key=lambda v:
              (sum(w in placed for w in A[v]),len(A[v]),-v))
        order.append(v)
        placed.add(v)
    rank={v:i for i,v in enumerate(order)}
    before=[[w for w in A[v] if rank[w]<i] for i,v in enumerate(order)]
    close=[[] for _ in order]
    for s in A:
        if len(s)==3:
            close[max(map(rank.get,s))].append(tuple(s))
    c=[-1]*n
    templates=set()
    ports=[(v,*A[v],w5[j]) for j,v in enumerate(T)]
    def dfs(i,used):
        if i==n:
            t=0
            for v,x,y,w in ports:
                a,b,d=c[v],c[x],c[y]
                t+=w*pd[a,b if b==d else 6-a-b-d]
            templates.add(int(orbit[t]))
            return
        v=order[i]
        banned=0
        for w in before[i]:
            banned |= 1<<c[w]
        for h in range(min(used+1,4)):
            if (banned>>h)&1:
                continue
            c[v]=h
            for x,y,z in close[i]:
                a,b,d=c[x],c[y],c[z]
                if (a==b)+(a==d)+(b==d)!=1:
                    break
            else:
                dfs(i+1,max(used,h+1))
    dfs(0,0)
    S=np.zeros(K,dtype=np.uint8)
    if templates:
        S[expand[list(templates)].ravel()]=1
    return S

def unbounded_solver(L,R):
    n,E,T=L
    m,F,U=R
    N=n+m
    U=tuple(n+v for v in U)
    E=E+tuple((n+a,n+b) for a,b in F)
    A=adj(N,E)
    q={ab:i+1 for i,ab in enumerate(it.combinations(range(N),2))}
    def eq(a,b):
        return q[min(a,b),max(a,b)]
    C=[[-eq(a,b)] for a,b in E]
    for a,b,c in it.combinations(range(N),3):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(([-x,-y,z],[-x,y,-z],[x,-y,-z]))
    def triple(a,b,c,guard):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(guard+cl for cl in ([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    for s in A:
        if len(s)==3:
            triple(*s,[])
    for i,a in enumerate(T):
        for j,b in enumerate(U):
            h=len(q)+1+5*i+j
            C.append([-h,-eq(a,b)])
            triple(*A[a],b,[-h])
            triple(*A[b],a,[-h])
    solver=Solver(name="g4",bootstrap_with=C)
    def test(p):
        if not solver.solve(assumptions=[len(q)+1+5*p[j]+j for j in range(5)]):
            return None
        M=set(solver.get_model())
        c=[min([v]+[w for w in range(v) if eq(w,v) in M]) for v in range(N)]
        J=E+tuple((T[p[j]],U[j]) for j in range(5))
        assert all(c[a]!=c[b] for a,b in J)
        assert all(len({c[w] for w in s})==2 for s in adj(N,J))
        return c,J
    return solver,test

def four_certificate(n,J):
    A=adj(n,J)
    order=[]
    while len(order)<n:
        order.append(max(set(range(n))-set(order),key=lambda v:
                         (sum(w in order for w in A[v]),-v)))
    c=[-1]*n
    profile=[0]*(n+1)
    def rec(i):
        profile[i]+=1
        if i==n:
            return
        v=order[i]
        for h in range(4):
            if any(c[w]==h for w in A[v]):
                continue
            c[v]=h
            if all(-1 in (s:={c[z] for z in A[w]}) or len(s)==2 for w in A[v]):
                rec(i+1)
            c[v]=-1
    rec(0)
    assert profile[-1]==0
    return order,profile

caps=list(generate(13))
nc=Counter(c[0] for c in caps)
print("cap census",sorted(nc.items()),"elapsed",elapsed(),flush=True)
assert nc=={5:1,7:6,9:52,11:536,13:6374}
packed=np.empty((len(caps),K//8),dtype=np.uint8)
pop=np.zeros(K,dtype=np.int32)
sz=[]
for i,cap in enumerate(caps):
    s=signature(cap)
    packed[i]=np.packbits(s,bitorder="little")
    pop+=s
    sz.append(int(s.sum()))
    if i+1==len(caps) or caps[i+1][0]!=cap[0]:
        vals=sorted(sz[-nc[cap[0]]:])
        print("order/empty/min-positive/median/max",cap[0],vals.count(0),
              next(x for x in vals if x),vals[len(vals)//2],vals[-1],
              "elapsed",elapsed(),flush=True)

ids=[i for i in range(len(caps)) if sz[i]]
freq=pop[reverse].sum(axis=0)
priority=np.argsort(-freq,kind="stable")
# Rows are left states in decreasing posting size; columns are right matchings.
RT=np.ascontiguousarray(reverse[:,priority].T,dtype=np.intp)
nat=[int.from_bytes(row.tobytes(),"little") for row in packed]
def ranked(mask):
    s=np.unpackbits(np.frombuffer(mask.to_bytes(K//8,"little"),dtype=np.uint8),
                    bitorder="little")
    return np.flatnonzero(s[priority]).astype(np.int16)

# Every common-core state is an actual state of EVERY member. Its postings
# may be removed for the whole group; any remaining bits must be refined.
cores=[]
members=[]
for i in sorted(ids,key=lambda i:(sz[i],i)):
    for g,core in enumerate(cores):
        common=core&nat[i]
        if common.bit_count()>=512:
            cores[g]=common
            members[g].append(i)
            break
    else:
        cores.append(nat[i])
        members.append([i])
common_rows=[ranked(x).tolist() for x in cores]
extra=[None]*len(caps)
for g,group in enumerate(members):
    group.sort()
    for i in group:
        extra[i]=ranked(nat[i]^cores[g])
print("feasible caps/core groups/largest group",len(ids),len(cores),
      max(map(len,members)),"elapsed",elapsed(),flush=True)

def search():
    miss=Counter()
    badpairs=Counter()
    solved=0
    first_other=None
    for base in range(0,len(ids),96):
        B=ids[base:base+96]
        count=len(B)
        P=np.empty((K,15*count),dtype=np.uint8)
        for b,j in enumerate(B):
            s=np.unpackbits(packed[j],bitorder="little")
            P[:,15*b:15*b+15]=np.packbits(s[RT],axis=1,bitorder="little")
        # posts[t] contains precisely the oriented partners NOT accepting t.
        np.bitwise_not(P,out=P)
        posts=[int.from_bytes(row.tobytes(),"little") for row in P]
        full=(1<<(120*count))-1
        tail=[full^((1<<(120*b))-1) for b in range(count)]
        offsets={j:b for b,j in enumerate(B)}
        for g,group in enumerate(members):
            if group[0]>B[-1]:
                continue
            resid=full if group[0]<B[0] else tail[offsets[group[0]]]
            for t in common_rows[g]:
                resid &= posts[t]
                if not resid:
                    break
            if not resid:
                continue
            for i in group:
                if i>B[-1]:
                    break
                m=resid if i<B[0] else resid&tail[offsets[i]]
                if not m:
                    continue
                for t in extra[i]:
                    m &= posts[t]
                    if not m:
                        break
                while m:
                    b=((m&-m).bit_length()-1)//120
                    val=(m>>(120*b))&((1<<120)-1)
                    m ^= val<<(120*b)
                    j=B[b]
                    assert i<=j
                    key=(caps[i][0],caps[j][0])
                    miss[key]+=val.bit_count()
                    badpairs[key]+=1
                    solver,test=unbounded_solver(caps[i],caps[j])
                    try:
                        while val:
                            bit=val&-val
                            val-=bit
                            k=bit.bit_length()-1
                            # Independent plain-set disjointness check on every miss.
                            left=np.unpackbits(packed[i],bitorder="little")
                            right=np.unpackbits(packed[j],bitorder="little")
                            assert not (left & right[reverse[k]]).any()
                            result=test(perms[k])
                            if result is not None:
                                c,J=result
                                print("HIT: census IDs",i,j,"caps (n, edges, terminals)",
                                      caps[i],caps[j],"right->left matching",perms[k],
                                      "colouring left then right",c,flush=True)
                                print("independent exhaustive four-colour order/profile",
                                      four_certificate(len(c),J),flush=True)
                                return
                            solved+=1
                            if key[0]!=5 and first_other is None:
                                first_other=(i,j,caps[i],caps[j],perms[k])
                                print("first non-pentagon unrestricted-UNSAT join",
                                      first_other,flush=True)
                    finally:
                        solver.delete()
        if base%(96*12)==0 or base+count==len(ids):
            r=base+count
            print("processed partners / matchings / four-UNSAT / elapsed",
                  r,120*r*(r+1)//2,solved,elapsed(),flush=True)
    feasible=Counter(caps[i][0] for i in ids)
    total=0
    for a,b in it.combinations_with_replacement(sorted(nc),2):
        trials=120*(feasible[a]*feasible[b] if a!=b else feasible[a]*(feasible[a]+1)//2)
        total+=trials
        print("orders / matchings / four-UNSAT / affected cap pairs",
              (a,b),trials,miss[a,b],badpairs[a,b])
    assert total==120*len(ids)*(len(ids)+1)//2
    assert solved==sum(miss.values()) and miss[5,9]==20
    assert sum(v for (a,b),v in miss.items() if b<=11)==20
    print("COMPLETE: tested / four-UNSAT / unrestricted-feasible four-UNSAT",
          total,solved,0,"elapsed",elapsed(),flush=True)
search()
```
