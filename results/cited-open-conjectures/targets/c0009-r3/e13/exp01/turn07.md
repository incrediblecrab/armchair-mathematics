```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Minimize blue edges before choosing the anchor. Every remaining blue
# edge must create a red traversal if flipped. If minimization lowers
# the maximum degree to 15, that is the already refuted regular branch.
N=28
pool=IDPool()
F=[]
def new(): return pool.id()
def neg(x): return not x if type(x) is bool else -x
def add(f,*xs):
    if any(x is True for x in xs):return
    f.append([x for x in xs if x is not False])
def step(f,old,red,sub):
    if sub is False:return old
    if old is False and sub is True:return red
    z=new()
    add(f,neg(old),z);add(f,neg(red),neg(sub),z)
    add(f,-z,old,red);add(f,-z,old,sub)
    return z

X={e:new() for e in combinations(range(N),2)}
def x(i,j):return X[min(i,j),max(i,j)]
for i,j,k,l in combinations(range(N),4):
    add(F,-x(i,j),-x(j,k),-x(k,l),-x(l,i))
L,H={},{}
for h in range(1,N):
    for i in range(N-h):
        j=i+h
        for k in range(1,min(8,h)+1):
            for D,old,G,sub in ((L,(i,j-1,k),H,(i+1,j,k-1)),
                                (H,(i+1,j,k),L,(i,j-1,k-1))):
                a=D.get(old,False);b=True if k==1 else G.get(sub,False)
                if k==8:
                    add(F,neg(a));add(F,x(i,j),neg(b));D[i,j,k]=False
                else:D[i,j,k]=step(F,a,-x(i,j),b)

# U and V count outer edges preceding i->j and j->i respectively.
# The predecessor before i->j must come from strictly beyond j; before
# j->i it must come from strictly below i. Inner/outer witnesses can
# be glued because their other vertices are strictly inside/outside.
U,V={},{}
for h in range(N-1,0,-1):
    for i in range(N-h):
        j=i+h
        for k in range(1,8):
            if j+1<N:
                U[i,j,k]=step(F,U.get((i,j+1,k),False),-x(i,j+1),
                              True if k==1 else V.get((i,j+1,k-1),False))
            if i:
                V[i,j,k]=step(F,V.get((i-1,j,k),False),-x(i-1,j),
                              True if k==1 else U.get((i-1,j,k-1),False))

corners=[]
for (i,j),e in X.items():
    witnesses=[]
    for O,I,a,b in ((U,H,i+1,j),(V,L,i,j-1)):
        for p in range(8):
            s=True if p==0 else O.get((i,j,p),False)
            z=True if p==7 else I.get((a,b,7-p),False)
            if s is False or z is False:continue
            if s is True:witnesses.append(z)
            elif z is True:witnesses.append(s)
            else:
                u=new();add(F,-u,s);add(F,-u,z);witnesses.append(u)
    if not witnesses:corners.append((i,j))
    add(F,-e,*witnesses)
assert set(corners)=={(i,j) for i,j in X if min(i+j,54-i-j)<=6}

# Degree cap. The lower density is already implied by the red clauses;
# use the first seven endpoint states also to encode the peel slack.
def total(f,lits,cap):
    if len(lits)<=1:return list(lits)
    h=len(lits)//2
    a=total(f,lits[:h],cap);b=total(f,lits[h:],cap)
    c=[new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 1<=i+j<=len(c):
                add(f,-a[i-1] if i else False,-b[j-1] if j else False,c[i+j-1])
            if i+j<len(c):
                add(f,a[i] if i<len(a) else False,b[j] if j<len(b) else False,-c[i+j])
    for u,z in zip(c,c[1:]):add(f,-z,u)
    return c
deg=[]
for i in range(N):
    d=total(F,[x(i,j) for j in range(N) if i!=j],17)
    add(F,-d[16]);deg.append(d)
deficit=total(F,[-d[k] for d in deg for k in range(16)],29)
add(F,-deficit[28])
for mode in (0,1):
    misses=[]
    for k in range(1,8):
        if k%2==mode:misses.extend(neg(H[0,j,k]) for j in range(k,N))
        else:misses.extend(neg(L[i,27,k]) for i in range(N-k))
    ms=total(F,misses,15);add(F,-ms[14])
    for m in range(1,15):add(F,-ms[m-1],-deficit[28-2*m])

def safe(w,t,g=None,s=None):
    seq=list(range(t,16))+[-1]+list(range(t))
    if g is not None:
        k=t+g if g<=16-t else g-(17-t)
        segment=w[k:] if s else w[:k]
        if len(set(segment))!=2:return False
        seq.insert(g,-2)
    row=[0]*len(seq);col=row.copy()
    for h in range(1,len(seq)):
        for i in range(len(seq)-h):
            j=i+h;a,b=sorted((seq[i],seq[j]))
            if a==-1:continue
            if a==-2:
                if b>=0 and ((b>=k)==bool(s)):continue
            elif w[a]=="A" and w[b]=="B":continue
            l,r=1+col[j],1+row[i]
            if max(l,r)>=8:return False
            row[i]=max(row[i],l);col[j]=max(col[j],r)
    return True

aa=[a for a in combinations(range(16),8) if all(u<=2*i for i,u in enumerate(a))]
words=["".join("A" if i in a else "B" for i in range(16)) for a in aa]
mask=(1<<len(words))-1
As=[sum(1<<j for j,w in enumerate(words) if w[i]=="A") for i in range(16)]
red=[[0]*16 for _ in range(16)]
for i,j in combinations(range(16),2):red[i][j]=red[j][i]=mask^(As[i]&~As[j])
jobs=[]
for t in range(17):
    q=list(range(t,16))+list(range(t));bad=0
    for ns in combinations(q,9):
        for a,b,c,d,e,f,g,h,i in (ns,ns[::-1]):
            bad|=red[a][i]&red[i][b]&red[b][h]&red[h][c]&red[c][g]&red[g][d]&red[d][f]&red[f][e]
    jobs.extend((w,t) for j,w in enumerate(words) if not (bad>>j)&1)
assert len(jobs)==209
single={(w,t):{(g,s) for g in range(18) for s in (0,1) if safe(w,t,g,s)}
        for w,t in jobs}

def branch(v,w,t):
    f=list(F);add(f,deg[v][15])
    for i in range(v):add(f,-deg[i][15]);add(f,-deg[27-i][15])
    circ=list(range(v+1,28))+list(range(v))
    A={p:new() for p in circ};S={p:new() for p in circ}
    for lo,hi,positions,offset in ((t,16,list(range(v)),-t),
                                    (0,t,list(range(v+1,28)),17-t)):
        q={(i,k):new() for i in range(len(positions)+1)
           for k in range(max(lo,hi-len(positions)+i),min(hi,lo+i)+1)}
        add(f,q[0,lo]);add(f,q[len(positions),hi])
        for i,p in enumerate(positions):
            for k in range(lo,hi+1):
                u=q.get((i,k))
                if u is None:continue
                e=x(v,p)
                add(f,-u,-e,q.get((i+1,k+1),False))
                add(f,-u,e,q.get((i+1,k),False))
                if k<hi:add(f,-u,-e,A[p] if w[k]=="A" else -A[p])
                for s in (0,1):
                    if (k+offset,s) not in single[w,t]:
                        add(f,-u,e,-S[p] if s else S[p])
    for i,p in enumerate(circ):
        for z in circ[i+1:]:
            e=x(p,z)
            add(f,-x(v,p),-x(v,z),-e,A[p]);add(f,-x(v,p),-x(v,z),-e,-A[z])
            add(f,x(v,p),-x(v,z),-e,S[p]);add(f,x(v,z),-x(v,p),-e,-S[z])
    return f

def rup(f,lines):
    n=0;h=sha256()
    with Minisat22(bootstrap_with=f) as ck:
        for line in list(lines or [])+["0"]:
            if line.startswith("d"):continue
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok,(n,c)
            n+=1;h.update((" ".join(map(str,c))+" 0\n").encode())
            if not c:return n,h.digest()
            ck.add_clause(c)

def verify(model):
    pos=set(u for u in model if u>0)
    edges=[e for e,u in X.items() if u in pos]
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

print("blue-minimal encoding",len(F),"clauses;",len(corners),"unconditionally red corner edges",flush=True)
start=monotonic();done={};unknown=set();agg=sha256()
for v in [0,1,2,3,13,12,4,11,5,10,6,9,7,8]:
    js=[(w,t) for w,t in jobs if 0<=v-(16-t)<=11 and 0<=27-v-t<=11]
    for budget in (2500,20000,130000):
        for w,t in js:
            key=v,w,t
            if key in done:continue
            if monotonic()-start>233:break
            f=branch(v,w,t)
            with Glucose4(bootstrap_with=f,with_proof=True) as sol:
                sol.conf_budget(budget);res=sol.solve_limited()
                if res is True:verify(sol.get_model());raise SystemExit
                if res is None:unknown.add(key);continue
                num,h=rup(f,sol.get_proof());done[key]=num;unknown.discard(key)
                agg.update(bytes([v,t])+w.encode()+h)
        closed=sum(k[0]==v for k in done)
        print("anchor",v,"budget",budget,"checked",closed,"of",len(js),
              "elapsed",round(monotonic()-start,1),flush=True)
        if closed==len(js) or monotonic()-start>233:break
    if monotonic()-start>233:break
print("checked by anchor",dict(Counter(v for v,w,t in done)),"proof additions",sum(done.values()),
      "digest",agg.hexdigest(),"attempted unresolved",sorted(unknown),flush=True)
```
