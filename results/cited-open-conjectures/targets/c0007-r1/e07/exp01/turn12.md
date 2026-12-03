```python
from itertools import combinations
from collections import Counter, defaultdict
from pathlib import Path
from time import monotonic
import shutil, subprocess, tempfile
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Remaining p=8, |U|=11 branch: exactly one bad covered column b.
# T=U+b is a triangle-free 12-set. Keep b marked INSIDE each catalogue
# word. The contracted prefix root is blue to b and every other covered
# column, not just to the other columns. Record which side of b each
# inserted column occupies, and whether it actually hits b.
start=monotonic()
E12=tuple(combinations(range(12),2))
def bound(C,p,x,k,g=()):
    if k>=len(x): return
    if k<0: C.append(list(g)); return
    C.extend([*g,*c] for c in CardEnc.atmost(x,k,vpool=p,encoding=EncType.seqcounter).clauses)
def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as v:
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d': continue
            c=list(map(int,w)); assert c.pop()==0
            assert not v.propagate(assumptions=[-a for a in c])[0],n
            v.add_clause(c); n+=1
            if not c: return n
        assert not v.propagate()[0]
        return n

p=IDPool()
B={e:p.id() for e in E12}
C=[[B[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
for a,h,c,d,e,j in combinations(range(12),6):
    C.append([-B[a,j],-B[h,j],-B[h,e],-B[c,e],-B[c,d]])
for i in range(12): bound(C,p,[-v for e,v in B.items() if i in e],5)
bound(C,p,list(B.values()),38)
bound(C,p,[-v for v in B.values()],29)
words=[]
with Solver(name='g4',bootstrap_with=C) as s:
    while s.solve():
        pos=set(s.get_model())
        w=tuple(sum(1<<j for j in range(12) if j!=i and B[min(i,j),max(i,j)] in pos)
                for i in range(12))
        words.append(w)
        s.add_clause([-v if v in pos else v for v in B.values()])
assert len(words)==301
cat=[w for w in words if all(w[i]>>j&1 for i,j in combinations(range(8,12),2))]
assert len(cat)==100

src=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int B[12];
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
struct R{int g,m,d,eligible;};
// On the actual order (without root), return -1 for AP6, otherwise a
// bit mask of vertices which cannot also see the preceding root in blue.
int scan(R a,R b,int k,bool blue){
    int adj[14]={},order[14],n=0;
    for(int i=0;i<12;i++)adj[i]=B[i];
    R rs[2]={a,b};
    for(int h=0;h<k;h++){
        adj[12+h]=rs[h].m;
        for(int z=rs[h].m;z;z&=z-1)adj[ix(z)]|=1<<(12+h);
    }
    if(k==2&&blue){adj[12]|=1<<13;adj[13]|=1<<12;}
    for(int g=0;g<=12;g++){
        for(int h=0;h<k;h++)if(rs[h].g==g)order[n++]=12+h;
        if(g<12)order[n++]=g;
    }
    int seen=0,late=0,starts=0,pre[14]={},forbid=0;
    for(int t=0;t<n;t++){
        int v=order[t],z=adj[v]&seen;
        if(z&starts)forbid|=1<<v;
        for(int x=z&starts;x;x&=x-1)if(z&pre[ix(x)])return -1;
        int add=0;
        for(int x=z&late;x;x&=x-1)add|=pre[ix(x)];
        starts|=z&add;late|=z;pre[v]=seen;seen|=1<<v;
    }
    return forbid;
}
int sig(R a,int b){return a.d+6*((a.m>>b&1)+2*(a.g>b));}
int main(){
    int n;cin>>n;
    set<array<int,3>> singles;
    set<array<int,5>> pairs;
    int ct=0;
    while(n--){
        int e=0;for(int &x:B){cin>>x;e+=pc(x);}e/=2;
        R nil{};int eligible=4095&~scan(nil,nil,0,false);
        for(int j=0;j<12;j++)if(pc(B[j])<6)eligible&=~(1<<j);
        if(!eligible)continue;
        ct+=pc(eligible);
        bool clique[4096];clique[0]=true;
        for(int m=1;m<4096;m++){
            int r=m&(m-1);clique[m]=clique[r]&&!(r&~B[ix(m)]);
        }
        vector<R> rows;
        for(int g=0;g<=12;g++){
            int valid[4096];
            for(int m=0;m<4096;m++){
                valid[m]=eligible;
                if(pc(m)>42-e){valid[m]=0;continue;}
                for(int x=m;x&&valid[m];x&=x-1)valid[m]&=valid[m^(x&-x)];
                if(!valid[m])continue;
                R a{g,m,pc(m),0};int f=scan(a,nil,1,false);
                if(f<0||(f&(1<<12))){valid[m]=0;continue;}
                a.eligible=valid[m]&=~f;
                if(a.eligible){
                    rows.push_back(a);
                    for(int t=a.eligible;t;t&=t-1){
                        int b=ix(t);singles.insert({e,pc(B[b]),sig(a,b)});
                    }
                }
            }
        }
        for(const R &a:rows)for(const R &b:rows){
            int shared=a.eligible&b.eligible;
            if(!shared||a.g>b.g)continue;
            for(int blue=0;blue<=1;blue++){
                // Low-hit BLUE pairs are deliberately left unrestricted.
                if(blue&&a.d+b.d<6)continue;
                if(!blue&&!clique[4095^(a.m|b.m)])continue;
                int f=scan(a,b,2,blue);
                if(f<0||(f&(3<<12)))continue;
                for(int t=shared&~f;t;t&=t-1){
                    int j=ix(t);pairs.insert({e,pc(B[j]),blue,sig(a,j),sig(b,j)});
                }
            }
        }
    }
    cerr<<"marked catalogue positions "<<ct<<"\n";
    for(auto x:singles)cout<<"S "<<x[0]<<" "<<x[1]<<" "<<x[2]<<"\n";
    for(auto x:pairs)cout<<"P "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<" "<<x[4]<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'sig.cpp').write_text(src)
    cc=shutil.which('g++') or shutil.which('clang++')
    assert cc
    subprocess.run([cc,'-O3','-std=c++17',str(d/'sig.cpp'),'-o',str(d/'sig')],check=True)
    data=str(len(words))+'\n'+'\n'.join(' '.join(map(str,w)) for w in words)
    r=subprocess.run([str(d/'sig')],input=data,text=True,capture_output=True,check=True,
                     timeout=max(1,210-(monotonic()-start)))
print(r.stderr.strip(),flush=True)
single=defaultdict(set); pair=defaultdict(set)
for line in r.stdout.splitlines():
    tag,*z=line.split()
    e,d,*a=map(int,z)
    if tag=='S': single[e,d].add(a[0])
    else: pair[e,d,a[0]].add(tuple(a[1:]))
print("exact marked signature counts (e(T),degree_T(b)): singles,red pairs,high blue pairs",
      {k:(len(v),len(pair[*k,0]),len(pair[*k,1])) for k,v in sorted(single.items())},
      flush=True)

P=tuple(range(8)); D=tuple(range(8,14)); V=P+D
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
def formula(b,e,db):
    pool=IDPool()
    B={f:pool.id() for f in combinations(V,2)}
    C=[]
    def edge(i,j):return B[min(i,j),max(i,j)]
    def es(q):return [edge(i,j) for i,j in combinations(q,2)]
    def lo(ls,k,g=()):bound(C,pool,[-x for x in ls],len(ls)-k,g)
    def hi(ls,k,g=()):bound(C,pool,ls,k,g)
    O=tuple(v for v in D if v!=b)
    for q in combinations(P,3): C.append(es(q))
    for c in O:
        for i,j in combinations(P,2):C.append(es((i,j,c)))
    # b actually misses a red prefix edge.
    witnesses=[]
    for i,j in combinations(P,2):
        a=pool.id();witnesses.append(a)
        C.extend([[-a,-v] for v in es((i,j,b))])
    C.append(witnesses)
    for q in combinations(O,3): C.append(es(q))  # Turn 9's unmarked T test.
    for q in combinations(D,4): C.append(es(q))
    for q in combinations(V,5): C.append(es(q))
    for a,h,c,d,f,j in combinations(V,6):
        C.append([-edge(a,j),-edge(h,j),-edge(h,f),-edge(c,f),-edge(c,d)])
    for c in D:C.append([edge(i,c) for i in P])
    for i in P:lo([edge(i,j) for j in V if i!=j],6)
    hi([edge(b,j) for j in V if j!=b],16-db)
    opts={}
    hits=[]
    for c in O:
        z=opts[c]={s:pool.id() for s in sorted(single[e,db]) if s//12==int(c>b)}
        C.append(list(z.values()));hi(list(z.values()),1)
        # Keep hits into U only; edge c-b is already in B.
        u=[pool.id() for _ in range(42-e)]
        for s,g in z.items():
            bh=(s//6)%2
            C.append([-g,edge(c,b) if bh else -edge(c,b)])
            for j,h in enumerate(u,1):C.append([-g,h if j<=s%6-bh else -h])
        hits+=u
        inc=[edge(c,j) for j in V if j!=c]+u
        lo(inc,6);hi(inc,16)
    for c,d in combinations(O,2):
        for s,v in opts[c].items():
            for t,w in opts[d].items():
                if (s,t) not in pair[e,db,0]: C.append([-v,-w,edge(c,d)])
                if s%6+t%6>=6 and (s,t) not in pair[e,db,1]:C.append([-v,-w,-edge(c,d)])
    lo(list(B.values())+hits,87-e);hi(list(B.values())+hits,90-e)
    # m(S)<=56: the prefix union contraction has 18 vertices, and hits
    # all six covered columns. No lower bound other than L4(17) is used.
    suf=es(D)+hits
    lo(suf,47-e);hi(suf,56-e)
    for h in range(1,6):
        for A in combinations(O,h):
            g=[-v for v in es(A)]
            if h==5:C.append(g);continue
            if h<4:
                lo(es(P+A),L3[8+h],g)
                for i in P+A:hi([-edge(i,j) for j in P+A if i!=j],5,g)
                continue
            tags=[]
            for w in cat:
                z=pool.id();tags.append(z)
                for i,j in E12:
                    v=edge((P+A)[i],(P+A)[j])
                    C.append([-z,v if w[i]>>j&1 else -v])
            C.append(g+tags)
    return C,B,opts

pending=[];closed=Counter()
for e,db in sorted(single):
    for b in D:
        key=(e,db,b-7)
        if monotonic()-start>247:
            pending.append((key,'unrun'));continue
        C,B,opts=formula(b,e,db)
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as sol:
            sol.conf_budget(30000)
            res=sol.solve_limited()
            if res is False:
                n=rup(C,sol.get_proof() or [])
                closed[e,db]+=1
                print("checked projection UNSAT",key,"RUP",n,flush=True)
            elif res is True:
                pos=set(sol.get_model())
                mask=sum(1<<i for i,v in enumerate(B.values()) if v not in pos)
                sig=[next(s for s,g in opts[c].items() if g in pos) for c in sorted(opts)]
                pending.append((key,'feasible projection'))
                print("projection ONLY",key,hex(mask),sig,flush=True)
            else:
                pending.append((key,'unknown'))
                print("UNKNOWN",key,flush=True)
print("p=8,u=11,bad=1: checked positions per marked type",dict(closed),
      "not excluded",pending,flush=True)
```
