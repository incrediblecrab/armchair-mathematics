```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import hashlib, shutil, subprocess, tempfile
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Physical labels below are zero-based internally. Only cuts 0 and 1
# remain, so the sixteen neighbours occur in cyclic-ID order in both.
remaining={2:[16],3:[15,16],4:[15,16],5:[15,16],6:[16],21:[10],
           22:[9,10,11,12],23:list(range(8,14)),24:list(range(8,15)),
           25:list(range(10,15)),26:list(range(10,14))}
assert sum(map(len,remaining.values()))==35
def longest(b):
    h,n,_=b.shape
    L=np.ones((h,n),np.int8); Q=L.copy()
    for d in range(1,n):
        i=np.arange(n-d); j=i+d
        l=b[:,i,j]*(1+Q[:,j]); q=b[:,i,j]*(1+L[:,i])
        L[:,i]=np.maximum(L[:,i],l); Q[:,j]=np.maximum(Q[:,j],q)
    return L.max(axis=1)
W=np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
            if all(t<=2*j for j,t in enumerate(c))])
B=np.zeros((len(W),17,17),bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j]=B[:,j,i]=~(((W>>(i-1))&1).astype(bool)&~((W>>(j-1))&1).astype(bool))
branches=[]
for a in range(17):
    O=(np.arange(17)+a)%17; b=B[:,O][:,:,O]
    ix=np.flatnonzero(longest(b)<9); b=b[ix]; states=[[] for _ in ix]
    for g in range(18):
        h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
        bx=np.zeros((len(ix),18,18),bool); bx[:,old[:,None],old]=b
        for s in (0,1):
            allow=(O!=0)&((O<=h) if not s else (O>h))
            bx[:,g,old]=bx[:,old,g]=~allow
            mask=sum(1<<int(i) for i in O[allow])
            for k in np.flatnonzero(longest(bx)<9): states[k].append((g,s,mask))
    branches.extend((int(W[k]),a,t) for k,t in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)

left={i:list(range(2,8)) for i in (158,159,161,162,163,164,165,171,173,174)}
for i in (179,180,181,183,184,186,187,189,190,191,192,193,198,199,201):
    left[i]=[v for v in range(21,28) if not(v==27 and i in (180,181,183,184))
                                      and not(v==21 and i==181)]
ps=list(combinations(range(28),2))
P18=list(combinations(range(18),2))
J=np.zeros((18,18),np.int16)
for k,(i,j) in enumerate(P18,1): J[i,j]=J[j,i]=k
paths={}
for n in (17,18):
    for k,path in ((4,[0,1,2,3,0]),(9,[0,8,1,7,2,6,3,5,4])):
        ar=np.array(list(combinations(range(n),k)),np.int8)[:,path]
        paths[n,k]=ar[:,:-1],ar[:,1:]
def project(order,ini):
    n=len(order); o=np.array(order); val=ini.copy()
    pats=[J[o[u],o[v]] for u,v in (paths[n,4],paths[n,9])]
    while True:
        old=val.copy()
        for sg,p in zip((-1,1),pats):
            z=sg*val[p]; live=z.max(axis=1)<=0; n0=(z==0).sum(axis=1)
            assert not np.any(live&(n0==0))
            u=p[live&(n0==1)]; val[u[val[u]==0]]=sg
        if np.array_equal(old,val): return val
def role(i,w): return 2*i-1+((w>>(i-1))&1)
def outsider(g,s): return -1-2*g-s
def isout(r): return (not r%2) if r>0 else ((-1-r)%2==1)
projection={}
for ix in left:
    w,a,st=branches[ix]; O=[(a+i)%17 for i in range(17)]
    ini=np.zeros(len(P18)+1,np.int8)
    for i,j in combinations(range(17),2):
        if i==0: ini[J[i,j]]=1
        elif not (w>>(i-1)&1) or w>>(j-1)&1: ini[J[i,j]]=-1
    base=project(O,ini)
    vals={}
    def rec(r,s,value): vals[min(r,s),max(r,s)]=int(value)
    for i,j in combinations(range(1,17),2):
        rec(role(i,w),role(j,w),base[J[i,j]])
    for g,s,mask in st:
        pr=base.copy()
        for i in range(17):
            if not (mask>>i)&1: pr[J[i,17]]=-1
        pr=project(O[:g]+[17]+O[g:],pr)
        for i in range(1,17): rec(role(i,w),outsider(g,s),pr[J[i,17]])
    projection[ix]=vals

def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.cl=[]; self.top=0; self.memo={}
    def new(self):
        self.top+=1
        return self.top
    def add(self,*l):
        if not any(z is True for z in l):
            self.cl.append([z for z in l if z is not False])
    def AND(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or x==y: return x
        if x==-y: return False
        k=(min(x,y),max(x,y))
        if k not in self.memo:
            z=self.new(); self.memo[k]=z
            self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return self.memo[k]
    def OR(self,x,y): return neg(self.AND(neg(x),neg(y)))
    def any(self,L):
        L=list(L)
        if any(z is True for z in L): return True
        L=list(dict.fromkeys(z for z in L if z is not False))
        if not L: return False
        if len(L)==1: return L[0]
        if len(L)==2: return self.OR(*L)
        z=self.new(); self.add(-z,*L)
        for t in L: self.add(-t,z)
        return z
    def total(self,G,cap,full):
        G=[g for g in G if g]
        while len(G)>1:
            H=[]
            for h in range(0,len(G),2):
                if h+1==len(G): H.append(G[h]); continue
                A,B=G[h:h+2]
                Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
                for i in range(len(A)+1):
                    for j in range(len(B)+1):
                        if 1<=i+j<=len(Y):
                            self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                        if full and i+j<len(Y):
                            self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
                H.append(Y)
            G=H
        return G[0] if G else []
never={(i,j) for i,j in ps if not any(i>=(h+1)//2 and 27-j>=h//2 and j-i-1>=7-h for h in range(8))}
assert len(never)==28

def physical(f,v,m,ids):
    a=branches[ids[0]][1]
    viable=Counter(); words=Counter()
    for t,ix in enumerate(ids):
        w,_,st=branches[ix]
        for k in range(1,17): words[k,role(k,w)]|=1<<t
        for g,s,_ in st: viable[outsider(g,s)]|=1<<t
    nodes=[None,None]; unique={}
    @lru_cache(None)
    def visit(i,k,mask):
        if not mask or k>16 or k+28-i<16: return 0
        if i==28: return int(k==16)
        trans=[]
        if i==v:
            if k==(0 if a==0 else 16):
                z=visit(i+1,k,mask)
                if z: trans.append((0,z))
        else:
            if i!=m and i-k-int(i>v)<11:
                for s in (0,1):
                    r=outsider(k+int(i>v),s); z=visit(i+1,k,mask&viable[r])
                    if z: trans.append((r,z))
            if k<16 and ((i==m)==(k==7)) and (min(i,v),max(i,v)) not in never:
                for r in (2*k+1,2*k+2):
                    z=visit(i+1,k+1,mask&words[k+1,r])
                    if z: trans.append((r,z))
        if not trans: return 0
        key=i,tuple(trans)
        if key not in unique:
            unique[key]=len(nodes); nodes.append(key)
        return unique[key]
    root=visit(0,0,(1<<len(ids))-1)
    assert root>1
    levels=[[] for _ in range(28)]
    for t in range(2,len(nodes)): levels[nodes[t][0]].append(t)
    sel=[]; active={root:True}
    for i in range(28):
        incoming=defaultdict(list); byrole=defaultdict(list)
        for t in levels[i]:
            arcs=nodes[t][1]; ac=active[t]
            zs=[ac] if len(arcs)==1 else [f.new() for _ in arcs]
            if len(zs)>1:
                f.add(neg(ac),*zs)
                for z in zs: f.add(-z,ac)
                for z,y in combinations(zs,2): f.add(-z,-y)
            for (r,child),z in zip(arcs,zs):
                byrole[r].append(z); incoming[child].append(z)
        sel.append({r:f.any(ls) for r,ls in byrole.items()})
        active={t:f.any(ls) for t,ls in incoming.items()}
    @lru_cache(None)
    def flags(r,s):
        if r==0 or s==0: return 2 if max(r,s)>0 else 1
        if r<0 and s<0: return 3
        key=min(r,s),max(r,s); z=0
        for ix in ids:
            val=projection[ix].get(key)
            if val is not None: z|=2 if val==1 else 1 if val==-1 else 3
        return z or 3
    E={}; D={}
    for i in range(28):
        reach=defaultdict(set)
        for t in levels[i]:
            for r,child in nodes[t][1]: reach[child].add(r)
        for j in range(i+1,28):
            nxt=defaultdict(set); poss=set()
            for t,rs in reach.items():
                for s,child in nodes[t][1]:
                    poss.update((r,s) for r in rs); nxt[child].update(rs)
            reach=nxt; fl=0
            for r,s in poss: fl|=flags(r,s)
            if (i,j) in never: fl &= 1
            if fl==0: f.add()
            e=E[i,j]=False if fl<=1 else True if fl==2 else f.new()
            if v in (i,j):
                t=i+j-v; ds={isout(r) for r in sel[t]}
                z=next(iter(ds)) if len(ds)==1 else f.new()
                for r,sr in sel[t].items(): f.add(neg(sr),z if isout(r) else neg(z))
                D[i,j]=z if i==v else neg(z)
            else: D[i,j]=True if all(r>0 and s>0 for r,s in poss) else f.new()
            for r,s in poss:
                val=flags(r,s)
                if val!=3: f.add(neg(sel[i][r]),neg(sel[j][s]),e if val==2 else neg(e))
                if r>0 and s>0: f.add(neg(sel[i][r]),neg(sel[j][s]),D[i,j])
    return E,D

def build(v1,m1):
    f=CNF(); v=v1-1
    E,D=physical(f,v,m1-1,[i for i in left if v1 in left[i]])
    def ed(i,j): return E[min(i,j),max(i,j)]
    def arrow(i,j): return D[i,j] if i<j else neg(D[j,i])
    for i,j in ps:
        for k in range(28):
            if i!=k!=j: f.add(neg(ed(i,k)),neg(ed(k,j)),neg(D[i,j]) if i<k<j else D[i,j])
    for a,b,c,d in combinations(range(28),4):
        f.add(neg(ed(a,b)),neg(ed(b,c)),neg(ed(c,d)),neg(ed(a,d)))
    b={ij:neg(z) for ij,z in E.items()}
    T=[dict.fromkeys(ps,True)]; Q=[T[0]]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,28):
            for i in range(28-d):
                j=i+d; u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else f.OR(t[u],f.AND(b[u],T[-1][u]))
        for d in range(27,0,-1):
            for i in range(28-d):
                j=i+d; u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else f.OR(q[u],f.AND(b[u],Q[-1][u]))
        T.append(t); Q.append(q)
    for ij in ps:
        su=[f.AND(Q[h][ij],T[7-h][ij]) for h in range(8)]
        for z in su: f.add(neg(z),E[ij])
        f.add(neg(E[ij]),*su)
    A={(i,j):f.AND(ed(i,j),arrow(i,j)) for i in range(28) for j in range(28) if i!=j}
    defs=[]; mandatory=0; rank={}
    # Prefix ranks for saturated directional cliques. If x is outside
    # such a clique, the *specific* one or two neighbours of x in the
    # AP9 on C+{x} must be hit in red, not just any vertex of C.
    ap=(0,8,1,7,2,6,3,5,4)
    adjacent={r:[a for a in range(9) if abs(ap.index(a)-ap.index(r))==1] for r in range(9)}
    for i in range(28):
        sides=[]
        for d in (0,1):
            seq=[A.get((i,j) if not d else (j,i),False) for j in range(28)]
            # For late anchors apply the ranked condition first to the
            # physical extremes; for the anchor itself use every x.
            G=[True]+[False]*9; before=[]; at=[[] for _ in range(8)]
            for j,r in enumerate(seq):
                before.append(G)
                for t in range(8):
                    z=f.AND(r,f.AND(G[t],neg(G[t+1])))
                    if z is not False: at[t].append((j,z))
                G=[True]+[f.OR(G[k],f.AND(G[k-1],r)) for k in range(1,10)]
            f.add(neg(G[9]))
            sides.append([neg(z) for z in reversed(G[1:9])])
            for x in (range(28) if i==v else (0,1,26,27)):
                if x==i: continue
                hits={}
                def hit(t):
                    if t not in hits:
                        hits[t]=f.any(f.AND(z,ed(j,x)) for j,z in at[t] if j!=x)
                    return hits[t]
                for r,js in adjacent.items():
                    # x has r clique vertices strictly to its left.
                    f.add(neg(G[8]),seq[x],neg(before[x][r]),before[x][r+1],
                          *(hit(p-int(p>r)) for p in js))
        ds=f.total(sides,16,True)
        mn=2 if i==27 else int(i<v)
        if mn: f.add(ds[mn-1])
        if i==v: f.add(neg(ds[0]))
        else: defs.append(ds[mn:])
        mandatory+=mn
    budget=28-mandatory
    U=f.total(defs,budget+1,False); f.add(neg(U[budget]))
    f.add(*(neg(ed(i,27)) for i in range(12)))
    return f.cl,E

# Verify by reverse unit propagation with watched literals. Root-level
# units are kept across additions; decision assumptions are undone.
# No solver, branching, clause learning or RAT steps in this checker.
checker=r'''
#include <algorithm>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 FILE *in=fopen(argv[1],"rb");if(!in)return 2;
 int n,m; if(fread(&n,4,1,in)!=1||fread(&m,4,1,in)!=1)return 2;
 vector<vector<int>> db,wt(2*n+2); vector<int> val(n+1),tr; int head=0;
 auto ix=[](int l){return 2*abs(l)+(l<0);};
 auto ev=[&](int l){return l>0?val[l]:-val[-l];};
 auto push=[&](int l){int v=ev(l);if(v)return v>0;val[abs(l)]=l>0?1:-1;tr.push_back(l);return true;};
 auto prop=[&](){
   while(head<(int)tr.size()){
     int l=-tr[head++];auto &ws=wt[ix(l)];
     for(int k=0;k<(int)ws.size();){
       int id=ws[k];auto &c=db[id];if(c[0]==l)swap(c[0],c[1]);
       if(c[1]!=l)abort();
       if(ev(c[0])>0){++k;continue;}
       int t=2;while(t<(int)c.size()&&ev(c[t])<0)++t;
       if(t<(int)c.size()){
         swap(c[1],c[t]);wt[ix(c[1])].push_back(id);ws[k]=ws.back();ws.pop_back();
       }else{if(!push(c[0]))return false;++k;}
     }
   }return true;
 };
 auto install=[&](vector<int> c){
   sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
   for(int l:c)if(ev(l)>0)return true;
   c.erase(remove_if(c.begin(),c.end(),[&](int l){return ev(l)<0;}),c.end());
   if(c.empty())return false;
   if(c.size()==1)return push(c[0])&&prop();
   int t=db.size();db.push_back(c);wt[ix(c[0])].push_back(t);wt[ix(c[1])].push_back(t);return true;
 };
 int adds=0;
 for(int k=0;;k++){
   int sz;if(fread(&sz,4,1,in)!=1)break;
   if(sz<0)return 2;vector<int> c(sz);if(fread(c.data(),4,sz,in)!=(size_t)sz)return 2;
   for(int l:c)if(abs(l)>n||!l)return 2;
   if(k>=m){
     int old=tr.size();bool ok=true;
     for(int l:c)if(!push(-l)){ok=false;break;}
     if(ok)ok=prop();
     while((int)tr.size()>old){val[abs(tr.back())]=0;tr.pop_back();}head=old;
     if(ok)return 3;adds++;
   }
   if(!install(c)){printf("%d\n",adds);return 0;}
 }
 return 4;
}'''
def verify(C,proof,td):
    from array import array
    n=max((abs(x) for c in C for x in c),default=1)
    A=array('i',[n,len(C)]); assert A.itemsize==4
    for c in C:
        A.append(len(c)); A.extend(c)
    for line in proof:
        if line.startswith('d'): continue
        c=list(map(int,line.split())); assert c.pop()==0
        A.append(len(c)); A.extend(c)
    with (td/"db").open("wb") as out: A.tofile(out)
    p=subprocess.run([str(td/"check"),str(td/"db")],capture_output=True,text=True)
    return int(p.stdout) if p.returncode==0 else None

def decode(E,model):
    yes=set(z for z in model if z>0)
    R=np.zeros((28,28),np.int64)
    for ij,z in E.items(): R[ij]=z is True or (z is not False and z in yes)
    b=np.triu(1-R,1); L=b.copy(); Q=b.copy()
    for m in range(3,10):
        ll=np.zeros_like(L); qq=np.zeros_like(Q)
        for i,j in ps:
            ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
            qq[i,j]=b[i,j]*L[i,i+1:j].sum()
        L,Q=ll,qq
    cnt=int((R*(R@R@R)).sum()),int(L.sum())
    print("WITNESS MC4/AP9, red edges, rows",cnt,int(R.sum()),
          " ".join(format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,28)),'x') for i in range(28)),flush=True)
    assert cnt==(0,0)

order=sorted(((v,m) for v,ls in remaining.items() for m in ls),
             key=lambda p:(0 if p[0]<=6 else 1,abs(p[1]-(16 if p[0]<=6 else 8)),p[0]))
start=monotonic(); done=[]; H=hashlib.sha256()
with tempfile.TemporaryDirectory(prefix="anchor-rup-") as tmp:
    td=Path(tmp); (td/"check.cpp").write_text(checker)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(td/"check.cpp"),"-o",str(td/"check")],check=True)
    assert verify([[1,2],[1,-2],[-1,2],[-1,-2]],["1 0","0"],td) in (1,2)
    assert verify([[1,2]],["1 0","0"],td) is None
    for v,m in order:
        if monotonic()-start>233: break
        C,E=build(v,m)
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
            s.conf_budget(52000); ans=s.solve_limited()
            if ans is True: decode(E,s.get_model()); break
            if ans is None: nr="UNKNOWN"
            else:
                nr=verify(C,s.get_proof(),td)
                if nr is not None:
                    done.append((v,m,nr)); H.update(f"{v} {m} {nr}\n".encode())
        print("anchor,eighth,checked RUP additions,elapsed",v,m,nr,round(monotonic()-start,1),flush=True)
print("new checked",done,"digest",H.hexdigest())
print("remaining",sorted(set(order)-{(v,m) for v,m,_ in done}))
```
