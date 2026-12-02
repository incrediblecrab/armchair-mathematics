```python
from pathlib import Path
import subprocess, tempfile, shutil, math, hashlib
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="dd38-sweep-", dir=".")).resolve()
src = work / "sweep.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
static U mask(int h){return (U(1)<<h)-1;}
static U gray(U r){return r^(r>>1);}
static U inv(U x){for(int j=1;j<64;j*=2)x^=x>>j;return x;}
static bool one(U a,U b){U d=a^b;return d && !(d&(d+1));}

// In rank coordinates the two pieces of the rotated word are each
// unchanged or complemented. The last digit remains the word parity.
static U rotated(U r,int n,int j){
    int l=n-j;
    U b=(r>>l)&1, m=mask(l);
    return (((r&m)^(b?m:0))<<j)|((r>>l)^((b^(r&1))?mask(j):0));
}
struct Node {int first=-1,last=-1,count=0,nonunit=0; bool bad=false;};
static Node mergeN(Node a,Node b){
    if(!a.count)return b;
    if(!b.count)return a;
    return {a.first,b.last,a.count+b.count,
            a.nonunit+b.nonunit+(b.first>a.last+1),
            a.bad||b.bad||!one(a.last,b.first)};
}
struct Sweep{
    int n,k,z,Q,P;
    vector<array<Node,3>> tree;
    U count=0,nonunit=0,bad=0,prev=0;
    vector<U> observed;
    ofstream output;
    Sweep(int n_,const char* path):n(n_),k((n+1)/2),z(n-k),
        Q(1<<z),P(1<<k),tree(2*Q),output(path){assert(output.good());}
    void pull(int v){
        for(int s=0;s<3;s++)tree[v][s]=mergeN(tree[2*v][s],tree[2*v+1][s]);
    }
    void emit(int v,int l,int h,int L,int H,int s,U base){
        if(H<=l||h<=L)return;
        Node w=tree[v][s];
        if(!w.count)return;
        if(L<=l&&h<=H&&!w.bad&&(n>13||h==l+1)){
            U a=base+w.first;
            if(count){
                assert(prev<a);
                nonunit+=(a>prev+1);
                if(!one(prev,a)){output<<prev<<" "<<a<<"\n";bad++;}
            }
            if(n<=13)observed.push_back(a);
            count+=w.count; nonunit+=w.nonunit; prev=base+w.last;
            return;
        }
        int m=(l+h)/2;
        emit(2*v,l,m,L,H,s,base);emit(2*v+1,m,h,L,H,s,base);
    }
    void run(){
        vector<pair<int,int>> expires;
        for(int q=0;q<Q;q++){
            // j>k: fixing q, increasing p by 1 increases r by 2^z
            // and changes rotated(r,j) by +/-2^(z-(n-j)). Each constraint
            // therefore accepts an initial interval of p, possibly empty.
            auto ok=[&](int p){
                U r=(U(p)<<z)|q;
                for(int j=k+1;j<n;j++)if(rotated(r,n,j)<r)return false;
                return true;
            };
            int lo=0,hi=P;
            while(lo<hi){int m=(lo+hi)/2;if(ok(m))lo=m+1;else hi=m;}
            if(lo){
                Node a={q,q,1,0,false};
                tree[Q+q][q&1]=tree[Q+q][2]=a;
                if(lo<P)expires.push_back({lo,q});
            }
        }
        for(int v=Q-1;v;v--)pull(v);
        sort(expires.begin(),expires.end());
        size_t e=0;
        for(int p=0;p<P;p++){
            while(e<expires.size()&&expires[e].first==p){
                int v=Q+expires[e++].second;tree[v]={};
                for(v/=2;v;v/=2)pull(v);
            }
            U base=U(p)<<z;
            int lo[2]={},hi[2]={Q/2,Q/2};
            for(int j=1;j<=k&&(lo[0]<hi[0]||lo[1]<hi[1]);j++){
                // j<=k: for fixed p and fixed parity c of q, rotated(r,j)
                // is affine in q with slope +2^j or -2^j. Intersect its
                // half-line with the current interval of t=(q-c)/2.
                bool decreasing=(base>>(n-j))&1;
                for(int c=0;c<2;c++)if(lo[c]<hi[c]){
                    auto ok=[&](int t){
                        U r=base+2*t+c;return rotated(r,n,j)>=r;
                    };
                    if(ok(decreasing?hi[c]-1:lo[c]))continue;
                    if(!ok(decreasing?lo[c]:hi[c]-1)){lo[c]=hi[c];continue;}
                    int a=lo[c],b=hi[c];
                    while(a<b){
                        int m=(a+b)/2;
                        if(decreasing?ok(m):!ok(m))a=m+1;else b=m;
                    }
                    if(decreasing)hi[c]=a;else lo[c]=a;
                }
            }
            int pts[]={lo[0],hi[0],lo[1],hi[1]};
            sort(pts,pts+4);
            for(int i=0;i<3;i++)if(pts[i]<pts[i+1]){
                int t=pts[i],s=(lo[0]<=t&&t<hi[0])+2*(lo[1]<=t&&t<hi[1]);
                if(s)emit(1,0,Q,2*t,2*pts[i+1],s-1,base);
            }
        }
        if(n<=13){
            vector<U> ref;
            for(U r=0;r<=mask(n);r++){
                U x=gray(r),y=x,best=r;
                for(int j=1;j<n;j++){
                    y=((y<<1)&mask(n))|(y>>(n-1));best=min(best,inv(y));
                    assert(rotated(r,n,j)==inv(y));
                }
                if(best==r)ref.push_back(r);
            }
            assert(ref==observed);
        }
        output.close();assert(output.good());
        cout<<n<<" "<<count<<" "<<nonunit<<" "<<bad<<" "<<prev<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    Sweep s(stoi(argv[1]),argv[2]);s.run();
}
''')
cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc
subprocess.run([cc,"-O3","-std=c++17",str(src),"-o",str(work/"sweep")],check=True)
def run(n):
    path=work/f"bad-{n}.txt"
    info=subprocess.check_output([str(work/"sweep"),str(n),str(path)],text=True)
    m,count,nonunit,bad,last=map(int,info.split())
    assert m==n and count==sum(1<<math.gcd(j,n) for j in range(n))//n
    data=path.read_bytes()
    pairs=[tuple(map(int,line.split())) for line in data.splitlines()]
    assert len(pairs)==bad and last^(last>>1)==(1<<n)-1
    return count,nonunit,pairs
for n in range(2,14):
    run(n)
print("All ranks and all rotated-rank formulas checked exhaustively at n=2..13.",flush=True)
n=38
count,nonunit,pairs=run(n)
def gray(r):return r^(r>>1)
def inv(x):
    for j in (1,2,4,8,16,32):x^=x>>j
    return x
def rotations(x):
    for _ in range(n):
        yield x
        x=((x<<1)&((1<<n)-1))|(x>>(n-1))
hist=Counter()
candidate=[]
for a,b in pairs:
    x,y=gray(a),gray(b)
    assert min(map(inv,rotations(x)))==a and min(map(inv,rotations(y)))==b
    s=f"{x:0{n}b}"
    h=next(h for h in range(1,n+1) if n%h==0 and s==s[:h]*(n//h))
    dist=(x^y).bit_count()
    graph=min((x^t).bit_count() for t in rotations(y))
    hist[h,s[:h].count("1")%2,dist,graph]+=1
    if h==n or s[:h].count("1")%2==0:
        candidate.append((a,b,s,f"{y:038b}",h,dist,graph))
print("FULL n=38, constants included: minima, pairs, nonunit gaps, displayed failures:",
      count,count-1,nonunit,len(pairs))
print("(primitive-root length, root weight mod 2, displayed distance, rotational distance):",dict(sorted(hist.items())))
print("nonexempt candidates",len(candidate),candidate[:8])
if pairs:
    a,b=max(pairs,key=lambda ab:ab[1]-ab[0])
    print("widest displayed failure:",a,b,f"{gray(a):038b}",f"{gray(b):038b}")
print("retained sweep and ALL failing pairs:",work,
      "failure-file SHA256",hashlib.sha256((work/"bad-38.txt").read_bytes()).hexdigest())
```
