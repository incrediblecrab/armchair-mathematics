```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from shutil import which
import numpy as np

# Exact joint projections on a different boundary domain: fix two normalized
# invariant weights to have binary gaps and leave the third weight arbitrary.
# By permuting invariant legs we may take the two fixed weights as inputs.
# We enumerate their entire tensor-product support, not a box in nu. A
# margin-one puzzle partitions a fiber, so counting all its row arrays
# computes the combined >=3 minus >=4 projection without termwise subtraction.
V = [(i,j) for i in range(9) for j in range(i,9)]
ix = {v:k for k,v in enumerate(V)}
op = defaultdict(list)
def edge(a,b):
    return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        op[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j: tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in op.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]] += z
tiles = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word); i=8-L; out=[]
    def walk(s,left,d,top,m):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in tiles:
            if bot!=word[s] or dl!=d: continue
            mm=m
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    if edge(u,v) not in eid: break
                    mm|=1<<eid[edge(u,v)]
            else:
                if s==L-1:
                    if r<2: out.append((top,r,left,mm))
                else:
                    for dn,t,rr in tiles:
                        if rr==r: walk(s+1,left,dn,top+(t,),mm)
    for d in (0,1): walk(0,d,d,(),0)
    return out
@cache
def puzzles(word):
    if not word: return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|ss) for top,r,d,m in strips(word)
            for J,K,ss in puzzles(top)]
B=np.zeros((3,256,45),dtype=int)
paths=([(0,i) for i in range(9)],[(i,8) for i in range(9)],[(i,i) for i in range(9)])
for o,path in enumerate(paths):
    for m in range(1,256):
        b=m&-m; k=b.bit_length()-1
        B[o,m]=B[o,m^b]
        B[o,m,ix[path[k+1]]]+=1
        B[o,m,ix[path[k]]]-=1
F=[]; puzzles_for={}; verified=0
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(s)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(lhs,R[ids].sum(axis=0))
            verified+=1
        if len(ss)==1:
            F.append((I,J,K));puzzles_for[I,J,K]=ids
assert len(F)==8499 and verified==9011
fs=set(F)
for a in range(8):
    for b in range(8):
        if a+b<8:
            assert (1<<a,1<<b,1<<(a+b)) in fs
        if a+b>=7:
            assert (255^(1<<a),255^(1<<b),255^(1<<(a+b-7))) in fs

P=[tuple((m>>i).bit_count() for i in range(8)) for m in range(128)]
D=[sum(k*(k-1)//2 for k in Counter(p).values()) for p in P]
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def pairkey(a,b):
    def orient(a,b):
        x,y=sorted((a,b),key=lambda m:(sum(P[m]),m))
        return (sum(P[x]),sum(P[x])+sum(P[y]),x,y)
    return min(orient(a,b),orient(rev[a],rev[b]))[2:]
pairs={pairkey(a,b) for a,b in combinations_with_replacement(range(128),2) if D[a]+D[b]<=11}
first={pairkey(5,127),pairkey(127,127)}
pairs=sorted(pairs,key=lambda ab:(ab not in first, sum(map(lambda m:sum(P[m]),ab)),ab))
print("Verified",verified,"puzzle identities and both strict Weyl bounds in the working orientation.",
      "Two-binary-input sectors to complete:",len(pairs),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using A=array<int,8>;
using H=array<int,3>;
struct Stats{long long weyl=0,high=0,strict=0,one=0,small[5]={};};
vector<H> fs;
int defect[128],rv[128],pairx,pairy,subsetidx[256],upper[256],attain[256];
A l,m,n,lo,hi,d,used;array<A,8>T;vector<array<A,8>> saved;
set<H> classes;Stats st;
int cap,ans;bool record,hit=false;
void sums(const A& a,int* s){
    s[0]=0;
    for(int k=1;k<256;k++)s[k]=s[k&(k-1)]+a[subsetidx[k]];
}
void row(int);
void letters(int r,int a,int left,const A& col){
    if(left>col[a])return;
    int high=min(left,m[a]-used[a]);
    if(a)high=min(high,used[a-1]-used[a]);
    int low=a?0:left;
    // The last row must consume every remaining copy.
    if(r==7)low=max(low,m[a]-used[a]);
    for(int z=low;z<=high;z++){
        T[r][a]=z;
        if(a)letters(r,a-1,left-z,col);
        else{
            for(int j=0;j<=r;j++)used[j]+=T[r][j];
            row(r+1);
            for(int j=0;j<=r;j++)used[j]-=T[r][j];
        }
        if(ans>=cap)return;
    }
}
void row(int r){
    if(r==8){
        if(used==m){ans++;if(record)saved.push_back(T);}
        return;
    }
    A col{};
    int v=r?l[r-1]-l[r]:d[0];
    for(int a=0;a<=r;a++){
        col[a]=v;
        if(r)v+=T[r-1][a];
    }
    letters(r,r,d[r],col);
}
int lr(int limit,bool keep){
    cap=limit;ans=0;record=keep;saved.clear();used.fill(0);
    for(auto& t:T)t.fill(0);
    for(int i=0;i<8;i++)d[i]=n[i]-l[i];
    row(0);return ans;
}
void arr(const char* label,const A& a){
    cout<<label;for(int z:a)cout<<" "<<z;cout<<"\n";
}
void test(){
    st.weyl++;
    int outmask=0;
    for(int i=0;i<7;i++)if(n[i]>n[i+1])outmask|=1<<i;
    if(defect[pairx]+defect[pairy]+defect[outmask]>11)return;
    st.high++;
    int ns[256];sums(n,ns);
    int mm=10000,w=-1;
    for(int k=1;k<255;k++){
        int v=upper[k]-ns[k];if(v<=0)return;
        if(v<mm){mm=v;w=attain[k];}
    }
    st.strict++;
    if(mm!=1)return;
    st.one++;
    H a={pairx,pairy,rv[outmask]},b={rv[pairx],rv[pairy],outmask};
    sort(a.begin(),a.end());sort(b.begin(),b.end());classes.insert(min(a,b));
    int c=lr(4,false);st.small[c]++;
    if(c==3 || (st.one==1)){
        assert(lr(4,true)==c);
        cout<<(c==3?"HIT":"CONTROL")<<" "<<c<<"\n";
        arr("L",l);arr("M",m);arr("N",n);
        auto h=fs[w];cout<<"FACET "<<h[0]<<" "<<h[1]<<" "<<h[2]<<"\n";
        for(auto& t:saved){
            cout<<"TABLE";for(auto& u:t)for(int z:u)cout<<" "<<z;cout<<"\n";
        }
        cout.flush();if(c==3)hit=true;
    }
}
void parts(int i,int rem,int prev){
    if(i==8){if(rem==0)test();return;}
    int low=lo[i],high=min(hi[i],prev),sl=0,sh=0;
    for(int j=i+1;j<8;j++){sl+=lo[j];sh+=hi[j];}
    low=max({low,rem-sh,(rem+7-i)/(8-i)});high=min(high,rem-sl);
    for(int z=low;z<=high && !hit;z++){n[i]=z;parts(i+1,rem-z,z);}
}
void sector(int a,int b){
    // Put the smaller content on the tableau alphabet.
    pairx=b;pairy=a;
    int trace=0;
    for(int i=0;i<8;i++){
        l[i]=__builtin_popcount(b>>i);m[i]=__builtin_popcount(a>>i);
        trace+=l[i]+m[i];lo[i]=0;hi[i]=1000;
    }
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        if(i+j<8)hi[i+j]=min(hi[i+j],l[i]+m[j]-1);
        if(i+j>=7)lo[i+j-7]=max(lo[i+j-7],l[i]+m[j]+1);
    }
    int ls[256],ms[256];sums(l,ls);sums(m,ms);
    fill(upper,upper+256,10000);
    for(int j=0;j<(int)fs.size();j++){
        auto [I,J,K]=fs[j];int v=ls[I]+ms[J];
        if(v<upper[K]){upper[K]=v;attain[K]=j;}
    }
    parts(0,trace,1000);
}
int main(){
    int nf,np;cin>>nf>>np;fs.resize(nf);
    for(auto& h:fs)cin>>h[0]>>h[1]>>h[2];
    for(int i=0;i<128;i++)cin>>defect[i]>>rv[i];
    for(int k=1;k<256;k++)subsetidx[k]=__builtin_ctz(k);
    vector<pair<int,int>> pairs(np);for(auto& p:pairs)cin>>p.first>>p.second;
    auto t0=chrono::steady_clock::now();int done=0;
    for(int b=0;b<35;b++){
        for(int i=np*b/35;i<np*(b+1)/35;i++){
            if(chrono::steady_clock::now()-t0>chrono::seconds(229) || hit)break;
            sector(pairs[i].first,pairs[i].second);
            if(!hit)done++;
        }
        if(done!=np*(b+1)/35 || hit)break;
        cout<<"BATCH "<<b+1<<" sectors "<<done<<" margin-one "<<st.one<<endl;
    }
    cout<<"TOTAL sectors "<<done<<"/"<<np<<" Weyl-strict trace candidates "<<st.weyl
        <<" high-dimension-support "<<st.high<<" Horn-strict "<<st.strict
        <<" margin-one "<<st.one<<" distinct margin-one class keys "<<classes.size()<<"\n";
    cout<<"Base count bins [0,1,2,3,>=4]:";
    for(auto c:st.small)cout<<" "<<c;cout<<endl;
}
'''
compiler=which("c++") or which("g++") or which("clang++")
assert compiler
with TemporaryDirectory(prefix="lr_binary_pair_") as tmp:
    src=Path(tmp)/"s.cpp"; exe=Path(tmp)/"s"
    src.write_text(cpp)
    run([compiler,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    data=(f"{len(F)} {len(pairs)}\n"+"\n".join(" ".join(map(str,h)) for h in F)+"\n"+
          "\n".join(f"{d} {r}" for d,r in zip(D,rev))+"\n"+
          "\n".join(f"{a} {b}" for a,b in pairs)+"\n")
    lines=run([str(exe)],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
for j,line in enumerate(lines):
    if line.startswith(("TOTAL","Base count","BATCH 35 ")):
        print(line)
    if not line.startswith(("CONTROL","HIT")):continue
    c=int(line.split()[1])
    l,m,n,h=[tuple(map(int,s.split()[1:])) for s in lines[j+1:j+5]]
    pts=[]
    for s in lines[j+5:j+5+c]:
        t=np.array(list(map(int,s.split()[1:]))).reshape(8,8)
        assert tuple(t.sum(axis=0))==m and tuple(t.sum(axis=1)+l)==n
        z=np.array([sum(l[b]+sum(t[b,:i]) for b in range(k)) for i,k in V])
        sl=R@z
        assert min(sl)>=0 and sum(sl[puzzles_for[h]])==1
        pts.append(z)
    assert len(set(map(tuple,pts)))==c
    print(line,"partitions",l,m,n,"physical facet",h,"defect rhombus per base witness",
          [next(k for k in puzzles_for[h] if R[k]@z==1) for z in pts])
    if not line.startswith("HIT"):continue
    # Seek the requested affine-rank certificate by exact rational LP.
    import sympy as sp
    from sympy.solvers.simplex import lpmax, lpmin
    interior=[k for k,(a,b) in enumerate(V) if 0<a<b<8]
    zz=sp.symbols("z:"+str(len(interior)))
    hive=list(map(int,pts[0]))
    for k,z in zip(interior,zz):hive[k]=z
    constraints=[]
    for a in R:
        s=sum(int(v)*z for v,z in zip(a,hive) if v)
        if not isinstance(s,int):constraints.append(s>=0)
        else:assert s>=0
    base=sp.Matrix(pts[0][interior].tolist())
    dirs=[];cert=[(1,pts[0].tolist())]
    while len(dirs)<3:
        normals=sp.Matrix(dirs).nullspace() if dirs else sp.eye(len(zz)).columnspace()
        found=False
        for w in normals:
            f=w.dot(sp.Matrix(zz)-base)
            for opt in (lpmax,lpmin):
                value,sol=opt(f,constraints)
                if value==0:continue
                vv=[sp.Rational(sol.get(z,0)) for z in zz]
                dd=int(sp.ilcm(*[z.q for z in vv]))
                num=dd*pts[0].copy()
                num[interior]=[int(z*dd) for z in vv]
                assert min(R@num)>=0
                dirs.append(list(sp.Matrix(vv)-base));cert.append((dd,num.tolist()))
                found=True;break
            if found:break
        if not found:break
    print("Exhaustive three base hives in lex (i,j) order:",[z.tolist() for z in pts],
          "rational hives (denominator,numerator):",cert,
          "exact affine rank:",sp.Matrix(dirs).rank())
```
