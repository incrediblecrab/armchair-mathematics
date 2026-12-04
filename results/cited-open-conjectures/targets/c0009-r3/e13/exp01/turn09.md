```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Fix the identities of the 17 core vertices, not their absolute positions.
# The other 11 vertices retain their relative order; their gaps and sides
# are SAT variables. One refutation now covers every absolute anchor
# position realizing the chosen word/cut.
start = monotonic()
aa = [a for a in combinations(range(16), 8) if all(u <= 2*i for i,u in enumerate(a))]
words = ["".join("A" if i in a else "B" for i in range(16)) for a in aa]
mask = (1 << len(words)) - 1
A = [sum(1 << j for j,w in enumerate(words) if w[i]=="A") for i in range(16)]
R = [[0]*16 for _ in range(16)]
for i,j in combinations(range(16),2):
    R[i][j] = R[j][i] = mask ^ (A[i] & ~A[j])
jobs = set()
for t in range(17):
    order = list(range(t,16)) + list(range(t))
    bad = 0
    for ns in combinations(order,9):
        for a,b,c,d,e,f,g,h,i in (ns,ns[::-1]):
            bad |= R[a][i]&R[i][b]&R[b][h]&R[h][c]&R[c][g]&R[g][d]&R[d][f]&R[f][e]
    jobs.update((w,t) for j,w in enumerate(words) if not (bad >> j)&1)
assert len(jobs)==209
def reflect(job):
    w,t=job
    return w[::-1].translate(str.maketrans("AB","BA")),16-t
# The perfect matching makes EVERY A a source with an outgoing blue edge
# and EVERY B a sink with an incoming blue edge. Reversing the circular
# order therefore exchanges the canonical rank classes.
assert {reflect(j) for j in jobs}==jobs
reps=sorted(j for j in jobs if j<=reflect(j))
print("word/cuts",len(jobs),"reflection orbits",len(reps),
      "self-reflecting",sum(j==reflect(j) for j in reps),flush=True)

def close(w,t,types,oo=None):
    core=list(range(t,16))+[-1]+list(range(t))
    seq=[]
    for g in range(18):
        seq.extend(17+i for i,(h,s) in enumerate(types) if h==g)
        if g<17:seq.append(g)
    n=len(seq); full=(1<<n)-1
    pos={x:i for i,x in enumerate(seq)}
    r=[0]*n;b=[0]*n
    def mark(rows,i,j):
        rows[i]|=1<<j;rows[j]|=1<<i
    for i,j in combinations(range(17),2):
        u,z=sorted((core[i],core[j]))
        if u<0:mark(b,pos[i],pos[j])
        elif w[u]!="A" or w[z]!="B":mark(r,pos[i],pos[j])
    cl=[sum(1<<pos[i] for i,u in enumerate(core) if u>=0 and w[u]==c) for c in "AB"]
    for s,(g,side) in enumerate(types):
        k=t+g if g<=16-t else g-(17-t)
        for i,u in enumerate(core):
            if u<0 or ((u>=k)!=bool(side)):mark(r,pos[17+s],pos[i])
    if oo is not None:mark(b if oo else r,pos[17],pos[18])
    while True:
        old=(tuple(r),tuple(b))
        row=[0]*n;col=row.copy();inner={}
        for h in range(1,n):
            for i in range(n-h):
                j=i+h;a,z=1+col[j],1+row[i]
                inner[i,j]=a,z
                if r[i]>>j&1:
                    if max(a,z)>=8:return None
                    row[i]=max(row[i],a);col[j]=max(col[j],z)
        row=[0]*n;col=row.copy()
        for h in range(n-1,0,-1):
            for i in range(n-h):
                j=i+h;a,z=1+row[i],1+col[j]
                u,v=inner[i,j]
                if max(a+u,z+v)>=9:mark(b,i,j)
                if r[i]>>j&1:
                    row[i]=max(row[i],z);col[j]=max(col[j],a)
        for i,j in combinations(range(n),2):
            c=b[i]&b[j]
            if not c:continue
            ins=(1<<j)-(1<<(i+1));ext=full&~(ins|(1<<i)|(1<<j))
            if c&ins and c&ext:return None
            side=ext if c&ins else ins
            for v,z in ((i,j),(j,i)):
                f=b[v]&side&~r[z]
                while f:
                    u=f&-f;f-=u;mark(r,z,u.bit_length()-1)
        for i in range(n):
            for c in cl:
                if c>>i&1 or b[i]&c:continue
                opts=c&~r[i]
                if not opts:return None
                if opts&(opts-1)==0:mark(b,i,opts.bit_length()-1)
            if r[i]&b[i] or b[i].bit_count()>16:return None
            if b[i].bit_count()==16:
                f=full&~(b[i]|r[i]|1<<i)
                while f:
                    u=f&-f;f-=u;mark(r,i,u.bit_length()-1)
        if sum(min(16,27-u.bit_count()) for u in r)+16*(28-n)<420:return None
        if old==(tuple(r),tuple(b)):break
    return {(i,j): int(bool(b[pos[i]]>>pos[j]&1))
            for i,j in combinations(range(n),2) if (r[pos[i]]|b[pos[i]])>>pos[j]&1}

def neg(x):return not x if type(x) is bool else -x
def formula(job):
    w,t=job
    core=close(w,t,[])
    assert core is not None
    singles={}
    for g in range(18):
        for s in (0,1):
            z=close(w,t,[(g,s)])
            if z is not None:singles[g,s]=z
    dom=sorted(singles);P=IDPool();F=[]
    def new():return P.id()
    def add(*c):
        if True in [z is True for z in c]:return
        F.append([z for z in c if z is not False])
    def bound(ls,k,lower=False):
        k-=sum(u is True for u in ls)
        vs=[u for u in ls if type(u) is not bool]
        if (lower and k<=0) or (not lower and k>=len(vs)):return
        if (lower and k>len(vs)) or (not lower and k<0):add();return
        fun=CardEnc.atleast if lower else CardEnc.atmost
        enc=EncType.cardnetwrk if len(vs)>60 else EncType.seqcounter
        F.extend(fun(vs,k,vpool=P,encoding=enc).clauses)
    O=list(range(17,28))
    typ={(p,u):new() for p in O for u in dom}
    for p in O:
        ls=[typ[p,u] for u in dom]
        add(*ls);bound(ls,1)
    # Opinions common to every singleton realization are genuine units.
    fixed={}
    for i,j in combinations(range(18),2):
        vals={z.get((i,j)) for z in singles.values()}
        if len(vals)==1 and None not in vals:fixed[i,j]=bool(vals.pop())
    X={}
    for i,j in combinations(range(28),2):
        e=(i,j if j<17 else 17)
        if i<17 and e in fixed:X[i,j]=fixed[e]
        else:X[i,j]=new()
    def x(i,j):return X[min(i,j),max(i,j)]
    for p in O:
        for u,z in singles.items():
            for (i,j),val in z.items():
                e=x(i,p if j==17 else j)
                if type(e) is bool:assert e==val
                else:add(-typ[p,u],e if val else -e)
    pre={}
    for p in O:
        for i in range(17):
            vals={u[0]<=i for u in dom}
            if len(vals)==1:pre[p,i]=vals.pop();continue
            z=pre[p,i]=new()
            for u in dom:add(-typ[p,u],z if u[0]<=i else -z)
    for p in O[:-1]:
        for i in range(17):add(neg(pre[p+1,i]),pre[p,i])
    def lt(i,j):
        if (i<17)==(j<17):return i<j
        if i>=17:return pre[i,j]
        return neg(pre[j,i])
    # Each ordered type pair is tested with both possible outsider-edge
    # colors; this also handles both within-gap side orders separately.
    pairblocks=0
    for u in dom:
        for v in dom:
            if u[0]>v[0]:continue
            feasible=[close(w,t,[u,v],z) is not None for z in (0,1)]
            if all(feasible):continue
            pairblocks+=1
            for p,q in combinations(O,2):
                block=[-typ[p,u],-typ[q,v]]
                if any(feasible):block.append(x(p,q) if feasible[1] else neg(x(p,q)))
                add(*block)
    for p in range(28):bound([x(p,q) for q in range(28) if q!=p],16)
    bound(list(X.values()),210,True)
    # Explicit transversals of the two eight-cliques.
    order=list(range(t,16))+[-1]+list(range(t))
    for ch in "AB":
        C=[i for i,z in enumerate(order) if z>=0 and w[z]==ch]
        for p in range(28):
            if p not in C:add(*(x(p,q) for q in C))
    # For every diagonal, choose the clockwise open arc on which ALL
    # common blue neighbors must lie. For red paths, an oriented red
    # edge receives its maximum inward length (in edges), capped at 7.
    arc={e:new() for e in X}
    heights={}
    def ht(i,j,k):
        if k==8:return False
        if k==1:return neg(x(i,j))
        if x(i,j) is True:return False
        key=i,j,k
        if key not in heights:
            z=heights[key]=new()
            add(-z,ht(i,j,k-1))
        return heights[key]
    for i,j,k in combinations(range(28),3):
        triple=(i,j,k)
        possibilities=[]
        for a,b,c in permutations(triple):
            q,r=lt(a,b),lt(b,c)
            if q is False or r is False:continue
            guard=tuple(neg(z) for z in (q,r) if z is not True)
            possibilities.append(((a,b,c),guard))
        if len(possibilities)==1:cw=True
        else:cw=new()
        for (a,b,c),guard in possibilities:
            even=(a,b,c) in ((i,j,k),(j,k,i),(k,i,j))
            if len(possibilities)>1:add(*guard,cw if even else -cw)
            else:assert even
            if x(a,c) is True:continue
            for outer,at in ((a,c),(c,a)):
                if x(at,b) is True:continue
                for h in range(1,8):
                    add(*guard,x(a,c),neg(ht(at,b,h)),ht(outer,at,h+1))
        for a,b,c,sgn in ((i,j,k,False),(j,k,i,False),(i,k,j,True)):
            e=arc[a,b]
            out=e if sgn else -e
            add(neg(x(a,c)),neg(x(b,c)),neg(cw),out)
            add(neg(x(a,c)),neg(x(b,c)),cw,-out)
    return F,X,typ,dom,pairblocks,P.top

def check(f,proof):
    digest=sha256();n=0
    with Minisat22(bootstrap_with=f) as ck:
        for line in list(proof or [])+["0"]:
            if line.startswith("d"):continue
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok,(n,c)
            digest.update((" ".join(map(str,c))+" 0\n").encode());n+=1
            if not c:return n,digest.digest()
            ck.add_clause(c)

def verify(X,typ,dom,model):
    pos={u for u in model if u>0}
    types=[next(u for u in dom if typ[p,u] in pos) for p in range(17,28)]
    seq=[]
    for g in range(18):
        seq.extend(17+i for i,u in enumerate(types) if u[0]==g)
        if g<17:seq.append(g)
    assert len(seq)==28
    M=[[False]*28 for _ in range(28)];edges=[]
    for i,j in combinations(range(28),2):
        u=X[tuple(sorted((seq[i],seq[j])))]
        if (u if type(u) is bool else u in pos):
            M[i][j]=M[j][i]=True;edges.append((i,j))
    a=b=n=0
    for i,j,k,l,m,o,p,q,r in combinations(range(28),9):
        n+=1
        a+=not(M[i][r] or M[r][j] or M[j][q] or M[q][k] or M[k][p] or M[p][l] or M[l][o] or M[o][m])
        b+=not(M[r][i] or M[i][q] or M[q][j] or M[j][p] or M[p][k] or M[k][o] or M[o][l] or M[l][m])
    c=sum(M[i][j] and M[j][k] and M[k][l] and M[l][i] for i,j,k,l in combinations(range(28),4))
    print("ORDERED BLUE EDGES",edges,"9-sets",n,"4-sets",20475,"counts",a,b,c,flush=True)
    assert (n,a,b,c)==(6906900,0,0,0)

# First check that this merge encoding yields the correct circular bit
# even when only one order is possible and it is not the label order.
# Handle that case by keeping the explicit guards for constant comparisons:
# patch the constant cw value at formula construction rather than relabeling
# vertices (the red pattern is not rotation invariant).
import inspect
source=inspect.getsource(formula)
source=source.replace("if len(possibilities)==1:cw=True",
    "if len(possibilities)==1:cw=possibilities[0][0] in ((i,j,k),(j,k,i),(k,i,j))")
source=source.replace("else:assert even","else:assert even==cw")
exec(source,globals())

reps.sort(key=lambda j:(abs(j[1]-8),sha256(j[0].encode()+bytes([j[1]])).digest()))
checked={};agg=sha256();unknown=[]
for job in reps:
    if monotonic()-start>225:break
    f,X,typ,dom,np,nv=formula(job)
    with Glucose4(bootstrap_with=f,with_proof=True) as sol:
        sol.conf_budget(18000)
        res=sol.solve_limited()
        if res is True:
            print("model at core",job,flush=True);verify(X,typ,dom,sol.get_model());raise SystemExit
        if res is False:
            count,h=check(f,sol.get_proof());checked[job]=count
            agg.update(job[0].encode()+bytes([job[1]])+h)
        else:unknown.append(job)
    print(job,"types",len(dom),"restricted type pairs",np,"CNF",nv,len(f),
          "RUP "+str(checked[job]) if job in checked else "UNKNOWN",
          "seconds",round(monotonic()-start,1),flush=True)
covered=set(checked)|{reflect(j) for j in checked}
print("checked degree-16 word/cuts",len(covered),"of 209; additions",sum(checked.values()),
      "digest",agg.hexdigest(),"checked representatives",sorted(checked),
      "attempted unknown",len(unknown),flush=True)
```
