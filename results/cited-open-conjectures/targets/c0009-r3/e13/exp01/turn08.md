```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

# Impose the rank-word AND single-outsider-side restrictions simultaneously
# at every degree-15/16 vertex. A single distinguished anchor leaves most
# of these mutually dependent restrictions unused. All cuts remain linear.
start = monotonic()
jobs = []
for na, nb in [(8,8), (8,7), (7,8)]:
    d = na+nb
    ws = []
    for aa in combinations(range(d),na):
        w = "".join("A" if i in aa else "B" for i in range(d))
        free = matched = 0
        for c in w:
            if c=="A": free+=1
            elif free: free-=1; matched+=1
        if matched==d-8: ws.append(w)
    assert len(ws)==1430
    allw=(1<<len(ws))-1
    aa=[sum(1<<j for j,w in enumerate(ws) if w[i]=="A") for i in range(d)]
    r=[[0]*d for _ in range(d)]
    for i,j in combinations(range(d),2):
        r[i][j]=r[j][i]=allw^(aa[i]&~aa[j])
    ncuts=0
    for t in range(d+1):
        order=list(range(t,d))+list(range(t))
        bad=0
        for nine in combinations(order,9):
            for a,b,c,e,f,g,h,i,j in (nine,nine[::-1]):
                bad|=r[a][j]&r[j][b]&r[b][i]&r[i][c]&r[c][h]&r[h][e]&r[e][g]&r[g][f]
        for j,w in enumerate(ws):
            if bad>>j&1: continue
            ncuts+=1
            if w.startswith("B"):continue   # canonical ranks
            core=order[:d-t]+[-1]+order[d-t:]
            opts=set()
            for gap in range(d+2):
                k=t+gap if gap<=d-t else gap-(d-t+1)
                seq=core[:gap]+[-2]+core[gap:]
                for side in (0,1):
                    segment=w[k:] if side else w[:k]
                    if any(w.count(c)==8 and c not in segment for c in "AB"):continue
                    row=[0]*len(seq);col=row.copy();fail=False
                    for span in range(1,len(seq)):
                        for lo in range(len(seq)-span):
                            hi=lo+span;u,z=sorted((seq[lo],seq[hi]))
                            if u==-1:continue
                            if u==-2:
                                if z>=0 and ((z>=k)==bool(side)):continue
                            elif w[u]=="A" and w[z]=="B":continue
                            a,b=1+col[hi],1+row[lo]
                            if max(a,b)>=8:fail=True;break
                            row[lo]=max(row[lo],a);col[hi]=max(col[hi],b)
                        if fail:break
                    if not fail:opts.add((gap,side))
            jobs.append((d,d-t,w[t:]+w[:t],opts))
    print("split",na,nb,"all core cuts",ncuts,flush=True)
    assert ncuts==(209 if d==16 else 374)

# A four-letter row: outsider-prefix, outsider-suffix, neighbor-A,
# neighbor-B. Compile the UNION over core words and gap placements as a
# reduced decision diagram. State (p,k,J): p absolute positions read,
# k neighbors read, J the bitset of still-compatible word/cut records.
# The absolute anchor must be crossed at exactly its prescribed k.
ALL=(1<<len(jobs))-1
D={d:sum(1<<j for j,z in enumerate(jobs) if z[0]==d) for d in (15,16)}
CUT=[sum(1<<j for j,z in enumerate(jobs) if z[1]==k) for k in range(17)]
letter={}
for after in (0,1):
    for k in range(17):
        for c in range(4):
            good=0
            for j,(d,h,w,opts) in enumerate(jobs):
                if (after and k<h) or (not after and k>h):continue
                if c<2:
                    yes=(k+after,c) in opts
                else:
                    yes=k<d and (after or k<h) and w[k]=="AB"[c-2]
                if yes:good|=1<<j
            letter[after,k,c]=good

N=28
F=[];top=0
def new():
    global top
    top+=1
    return top
def neg(u):return not u if type(u) is bool else -u
def add(f,*c):
    if any(u is True for u in c):return
    f.append([u for u in c if u is not False])
X={e:new() for e in combinations(range(N),2)}
def x(i,j):return X[min(i,j),max(i,j)]
T={(i,j):new() for i in range(N) for j in range(N) if i!=j}
for v in range(N):
    circ=list(range(v+1,N))+list(range(v))
    for p,q in combinations(circ,2):
        vp,vq,pq=x(v,p),x(v,q),x(p,q)
        add(F,-vp,-vq,-pq,-T[v,p]);add(F,-vp,-vq,-pq,T[v,q])
        add(F,vp,-vq,-pq,T[v,p]);add(F,vq,-vp,-pq,-T[v,q])
for i,j,k,l in combinations(range(N),4):
    add(F,-x(i,j),-x(j,k),-x(k,l),-x(i,l))

# Blue-minimization is used ONLY for the corner units. An edge i,j can
# lie in an alternating traversal on 9 vertices only if i+j>=7 and
# 54-i-j>=7, as seen directly by inspecting the eight pattern edges.
pat=(0,8,1,7,2,6,3,5,4)
for i,j in X:
    possible=False
    for seq in (pat,tuple(8-u for u in pat)):
        for u,z in zip(seq,seq[1:]):
            a,b=sorted((u,z))
            if i>=a and j-i>=b-a and 27-j>=8-b:possible=True
    if not possible:add(F,-x(i,j))

def total(f,ls,cap):
    if len(ls)==1:return ls
    h=len(ls)//2
    a,b=total(f,ls[:h],cap),total(f,ls[h:],cap)
    c=[new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 1<=i+j<=len(c):
                add(f,-a[i-1] if i else False,-b[j-1] if j else False,c[i+j-1])
            if i+j<len(c):
                add(f,a[i] if i<len(a) else False,b[j] if j<len(b) else False,-c[i+j])
    for u,v in zip(c,c[1:]):add(f,-v,u)
    return c
deg=[]
for i in range(N):
    z=total(F,[x(i,j) for j in range(N) if j!=i],17)
    add(F,-z[16]);deg.append(z)
deficit=total(F,[-d[k] for d in deg for k in range(16)],29)
add(F,-deficit[28])

L={};H={}
for h in range(1,N):
    for i in range(N-h):
        j=i+h
        for k in range(1,min(8,h)+1):
            for dest,oldkey,other,sub in (
                (L,(i,j-1,k),H,(i+1,j,k-1)),
                (H,(i+1,j,k),L,(i,j-1,k-1))):
                old=dest.get(oldkey,False)
                inner=True if k==1 else other.get(sub,False)
                z=False if k==8 else new()
                dest[i,j,k]=z
                add(F,neg(old),z);add(F,x(i,j),neg(inner),z)
                add(F,neg(z),old,-x(i,j));add(F,neg(z),old,inner)
for mode in (0,1):
    misses=[]
    for k in range(1,8):
        if k%2==mode:misses.extend(-H[0,j,k] for j in range(k,N))
        else:misses.extend(-L[i,27,k] for i in range(N-k))
    ms=total(F,misses,15);add(F,-ms[14])
    for m in range(1,15):add(F,-ms[m-1],-deficit[28-2*m])

# Constants in cached mux keys must not alias SAT variables +/-1.
# Use integer sentinels outside the possible variable range internally.
TRUE=1000000000;FALSE=-TRUE
sizes=[]
def compile_row(v):
    initial=len(F)
    @lru_cache(None)
    def mux(sel,lo,hi):
        if lo==hi:return lo
        if lo==FALSE and hi==TRUE:return sel
        if lo==TRUE and hi==FALSE:return -sel
        y=new()
        for cc in ((sel,-y,lo),(sel,y,-lo),(-sel,-y,hi),(-sel,y,-hi),
                   (-y,lo,hi),(y,-lo,-hi)):
            if TRUE not in cc:F.append([u for u in cc if u!=FALSE])
        return y
    @lru_cache(None)
    def build(p,k,mask):
        if not mask or k>16:return FALSE
        if p==28:return TRUE if mask & D.get(k,0) else FALSE
        if p==v:return build(p+1,k,mask&CUT[k])
        a=int(p>v)
        # Discard records that cannot reach the required count before the
        # cut, or cannot complete their word after the cut.
        if p<v:
            mask &= before[v-p,k]
        else:
            mask &= finish[28-p,k]
        if not mask:return FALSE
        child=[build(p+1,k+int(c>=2),mask&letter[a,k,c]) for c in range(4)]
        u=T[v,p]
        return mux(x(v,p),mux(u,child[0],child[1]),mux(u,child[2],child[3]))
    for d in (15,16):
        root=build(0,0,D[d])
        assert root!=FALSE
        if root!=TRUE:
            if d==16:add(F,-deg[v][15],root)
            else:add(F,-deg[v][14],deg[v][15],root)
    sizes.append((mux.cache_info().currsize,build.cache_info().currsize,len(F)-initial))
    mux.cache_clear();build.cache_clear()

before={};finish={}
for rem in range(29):
    for k in range(17):
        before[rem,k]=sum(1<<i for i,z in enumerate(jobs) if k<=z[1]<=k+rem)
        finish[rem,k]=sum(1<<i for i,z in enumerate(jobs) if k<=z[0]<=k+rem)
for v in range(28):
    compile_row(v)
    if v in (0,6,13,20,27):
        print("row",v,"(mux states, prefix states, appended clauses)",sizes[-1],
              "total clauses",len(F),"elapsed",round(monotonic()-start,1),flush=True)

def rup(f,lines):
    n=0;h=sha256()
    with Minisat22(bootstrap_with=f) as ck:
        for line in list(lines or [])+["0"]:
            if line.startswith("d"):continue
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-u for u in c])
            assert not ok,("not RUP",n,c)
            n+=1;h.update((" ".join(map(str,c))+" 0\n").encode())
            if not c:return n,h.hexdigest()
            ck.add_clause(c)

def verify(model):
    positive={u for u in model if u>0}
    edges=[e for e,u in X.items() if u in positive]
    M=[[False]*28 for _ in range(28)]
    for i,j in edges:M[i][j]=M[j][i]=True
    a=b=n=0
    for i,j,k,l,m,o,p,q,r in combinations(range(28),9):
        n+=1
        a+=not(M[i][r] or M[r][j] or M[j][q] or M[q][k] or M[k][p] or M[p][l] or M[l][o] or M[o][m])
        b+=not(M[r][i] or M[i][q] or M[q][j] or M[j][p] or M[p][k] or M[k][o] or M[o][l] or M[l][m])
    c=sum(M[i][j] and M[j][k] and M[k][l] and M[l][i] for i,j,k,l in combinations(range(28),4))
    print("ORDERED BLUE EDGES",edges,"9-sets",n,"4-sets",20475,"counts",a,b,c,flush=True)
    assert (n,a,b,c)==(6906900,0,0,0)

print("all-vertex CNF",top,"variables",len(F),"clauses",flush=True)
# Partition by edge count: deficit=448-2E is even. Each refutation
# concerns blue-minimal candidates of that size only. Reuse no proof
# obtained under unrecorded assumptions.
done={}
for budget in (2500,16000,90000):
    for delta in [0,28,2,26,4,24,6,22,8,20,10,18,12,16,14]:
        if delta in done:continue
        if monotonic()-start>228:break
        units=[[-deficit[delta]]]
        if delta:units.append([deficit[delta-1]])
        f=F+units
        with Glucose4(bootstrap_with=f,with_proof=True) as sol:
            sol.conf_budget(budget);res=sol.solve_limited()
            if res is True:verify(sol.get_model());raise SystemExit
            if res is False:done[delta]=rup(f,sol.get_proof())
        print("E",(448-delta)//2,"budget",budget,
              "checked "+str(done[delta]) if delta in done else "UNKNOWN",
              "elapsed",round(monotonic()-start,1),flush=True)
    if len(done)==15 or monotonic()-start>228:break
print("checked edge counts",sorted((448-d)//2 for d in done),
      "unresolved",sorted((448-d)//2 for d in range(0,29,2) if d not in done))
```
