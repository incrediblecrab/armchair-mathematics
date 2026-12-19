```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Group the degree-16 word/cuts by absolute anchor position. Choose a
# degree-16 vertex closest to either endpoint, reflecting so it is on
# the left. Thus v<=13, and all positions strictly closer to either
# endpoint have degree <=15. No rotation of the red pattern is used.
N=28
pool=IDPool()
F=[]
def new(): return pool.id()
def neg(z): return not z if type(z) is bool else -z
def put(f,*c):
    if any(z is True for z in c):return
    f.append([z for z in c if z is not False])
X={e:new() for e in combinations(range(N),2)}
def x(i,j):return X[min(i,j),max(i,j)]
for i,j,k,l in combinations(range(N),4):
    put(F,-x(i,j),-x(j,k),-x(k,l),-x(l,i))

# Exact unary merge. Item a[k-1] means that the sum is >=k.
def total(f,lits,cap):
    if len(lits)<=1:return list(lits)
    h=len(lits)//2
    a=total(f,lits[:h],cap); b=total(f,lits[h:],cap)
    c=[new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 1<=i+j<=len(c):
                put(f,neg(a[i-1]) if i else False,neg(b[j-1]) if j else False,c[i+j-1])
            if i+j<len(c):
                put(f,a[i] if i<len(a) else False,b[j] if j<len(b) else False,-c[i+j])
    for u,z in zip(c,c[1:]):put(f,-z,u)
    return c

deg=[]
for i in range(N):
    d=total(F,[x(i,j) for j in range(N) if i!=j],17)
    put(F,-d[16]);deg.append(d)
deficit=total(F,[-deg[i][k] for i in range(N) for k in range(16)],29)
put(F,-deficit[28])

L={};H={}
for h in range(1,N):
    for i in range(N-h):
        j=i+h
        for k in range(1,min(8,h)+1):
            for D,oldkey,G,sub in (
                (L,(i,j-1,k),H,(i+1,j,k-1)),
                (H,(i+1,j,k),L,(i,j-1,k-1))):
                old=D.get(oldkey,False)
                inner=True if k==1 else G.get(sub,False)
                z=False if k==8 else new()
                D[i,j,k]=z
                put(F,neg(old),z);put(F,x(i,j),neg(inner),z)
                put(F,neg(z),old,-x(i,j));put(F,neg(z),old,inner)

# A missing k-edge endpoint traversal costs one unavailable deletion
# slot in pass k of the appropriate alternating peel schedule. For EACH
# of the two schedules M <= E_blue-210; thus 2*M + degree_deficit <=28.
# A surviving edge in pass k yields the traversal by successively restoring
# a strictly shorter deleted edge at the shared right/left endpoint.
for mode in (0,1):
    misses=[]
    for k in range(1,8):
        if (k%2)==mode:
            misses.extend(-H[0,j,k] for j in range(k,N))
        else:
            misses.extend(-L[i,N-1,k] for i in range(N-k))
    assert len(misses)==168
    ms=total(F,misses,15)
    put(F,-ms[14])
    for m in range(1,15):put(F,-ms[m-1],-deficit[28-2*m])

def safe(w,t,g=None,s=None):
    core=list(range(t,16))+[-1]+list(range(t))
    if g is not None:
        k=t+g if g<=16-t else g-(17-t)
        # Both red eight-cliques require a blue neighbor of the outsider.
        available=w[:k] if s==0 else w[k:]
        if "A" not in available or "B" not in available:return False
        core.insert(g,-2)
    row=[0]*len(core);col=row.copy()
    for span in range(1,len(core)):
        for i in range(len(core)-span):
            j=i+span;u,z=sorted((core[i],core[j]))
            if u==-1:continue
            if u==-2:
                if z>=0 and ((z<k) != bool(s)):continue
            elif w[u]=="A" and w[z]=="B":continue
            a,b=1+col[j],1+row[i]
            if max(a,b)>=8:return False
            row[i]=max(row[i],a);col[j]=max(col[j],b)
    return True

# Generate the 209 core survivors with a word-parallel literal test.
aa=[a for a in combinations(range(16),8) if all(u<=2*i for i,u in enumerate(a))]
words=["".join("A" if i in a else "B" for i in range(16)) for a in aa]
assert len(words)==1430
allw=(1<<len(words))-1
As=[sum(1<<j for j,w in enumerate(words) if w[i]=="A") for i in range(16)]
red=[[0]*16 for _ in range(16)]
for i,j in combinations(range(16),2):red[i][j]=red[j][i]=allw^(As[i]&~As[j])
jobs=[]
for t in range(17):
    q=list(range(t,16))+list(range(t))
    bad=0
    for ns in combinations(q,9):
        for z in (ns,ns[::-1]):
            a,b,c,d,e,f,g,h,i=z
            bad|=red[a][i]&red[i][b]&red[b][h]&red[h][c]&red[c][g]&red[g][d]&red[d][f]&red[f][e]
    for j,w in enumerate(words):
        if not (bad>>j)&1:jobs.append((w,t))
assert len(jobs)==209
single={(w,t):{(g,s) for g in range(18) for s in (0,1) if safe(w,t,g,s)}
        for w,t in jobs}
print("base clauses",len(F),"base variables",pool.top,"core survivors",len(jobs),flush=True)

def anchor(v):
    f=list(F)
    put(f,deg[v][15])
    for i in range(v):put(f,-deg[i][15]);put(f,-deg[27-i][15])
    circ=list(range(v+1,28))+list(range(v))
    q={(i,k):new() for i in range(28)
       for k in range(max(0,i-11),min(i,16)+1)}
    put(f,q[0,0]);put(f,q[27,16])
    # Exactly one rank count before each position; explicit reverse
    # channeling would also work. Counts advance iff the vertex is in S.
    from pysat.card import CardEnc,EncType
    for i in range(28):
        qs=[q[i,k] for k in range(17) if (i,k) in q]
        if len(qs)>1:f.extend(CardEnc.atmost(qs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    digit=[new() for _ in range(16)]
    A={p:new() for p in circ};B={p:new() for p in circ}
    side={p:new() for p in circ}
    ok={(first,k,s):new() for first in (False,True) for k in range(17) for s in (0,1)}
    for i,p in enumerate(circ):
        e=x(v,p)
        put(f,-A[p],e);put(f,-B[p],e);put(f,-e,A[p],B[p]);put(f,-A[p],-B[p])
        for k in range(17):
            u=q.get((i,k))
            if u is None:continue
            put(f,-u,-e,q.get((i+1,k+1),False))
            put(f,-u,e,q.get((i+1,k),False))
            if k<16:
                put(f,-u,-A[p],digit[k]);put(f,-u,-B[p],-digit[k])
            for s in (0,1):
                put(f,-u,e,-side[p] if s else side[p],ok[p>v,k,s])
    for i,p in enumerate(circ):
        for z in circ[i+1:]:
            e=x(p,z)
            put(f,-x(v,p),-x(v,z),-e,A[p])
            put(f,-x(v,p),-x(v,z),-e,B[z])
            put(f,x(v,p),-x(v,z),-e,side[p])
            put(f,x(v,z),-x(v,p),-e,-side[z])
    for p in circ:
        for cls in (A,B):
            choices=[]
            for z in circ:
                if p==z:continue
                a=new();put(f,-a,cls[z]);put(f,-a,x(p,z));choices.append(a)
            put(f,cls[p],*choices)
    sels={}
    for w,t in jobs:
        if not (0<=27-v-t<=11 and 0<=v-(16-t)<=11):continue
        y=new();sels[w,t]=y
        put(f,-y,q[27-v,t])
        for i,ch in enumerate(w):put(f,-y,digit[i] if ch=="A" else -digit[i])
        for (first,k,s),u in ok.items():
            g=(17-t+k) if first else (k-t)
            if ((k>t if first else k<t) or (g,s) not in single[w,t]):
                put(f,-y,-u)
    put(f,*sels.values())
    return f,sels

def rup(f,proof):
    h=sha256();n=0
    with Minisat22(bootstrap_with=f) as ck:
        for line in list(proof or [])+["0"]:
            if line.startswith("d"):continue
            c=list(map(int,line.split()));assert c.pop()==0
            good,_=ck.propagate(assumptions=[-u for u in c])
            assert not good,("non-RUP addition",n,c)
            n+=1;h.update((" ".join(map(str,c))+" 0\n").encode())
            if not c:return n,h.hexdigest()
            ck.add_clause(c)

def verify(model):
    pos=set(u for u in model if u>0)
    edges=[e for e,u in X.items() if u in pos]
    m=[[False]*28 for _ in range(28)]
    for i,j in edges:m[i][j]=m[j][i]=True
    a=b=c=n=0
    for i,j,k,l,o,p,q,r,s in combinations(range(28),9):
        n+=1
        a+=not(m[i][s] or m[s][j] or m[j][r] or m[r][k] or m[k][q] or m[q][l] or m[l][p] or m[p][o])
        b+=not(m[s][i] or m[i][r] or m[r][j] or m[j][q] or m[q][k] or m[k][p] or m[p][l] or m[l][o])
    c=sum(m[i][j] and m[j][k] and m[k][l] and m[l][i] for i,j,k,l in combinations(range(28),4))
    print("ORDERED BLUE EDGES",edges,"9-sets",n,"4-sets",20475,"counts",a,b,c,flush=True)
    assert (n,a,b,c)==(6906900,0,0,0)

start=monotonic();done={};remaining=[]
for v in [13,0,12,1,11,2,10,3,9,4,8,5,7,6]:
    if monotonic()-start>225:break
    f,sels=anchor(v)
    with Glucose4(bootstrap_with=f,with_proof=True) as sol:
        sol.conf_budget(3500)
        res=sol.solve_limited()
        if res is True:
            verify(sol.get_model());raise SystemExit
        if res is False:done[v]=rup(f,sol.get_proof())
        else:remaining.append(v)
    print("closest anchor",v,"word/cuts",len(sels),"clauses",len(f),
          "checked proof" if v in done else "UNKNOWN",done.get(v,""),
          "elapsed",round(monotonic()-start,1),flush=True)
print("checked anchor positions",sorted(done),"unresolved",sorted(set(range(14))-done.keys()))
```
