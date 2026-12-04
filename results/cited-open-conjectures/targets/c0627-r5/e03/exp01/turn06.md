```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

# Fix an anchor from the 163 low-ten-coordinate anchors, but now let B use
# ANY 18 of the 39 remaining high masks. B need not be disjoint in span
# from A. Compute the number of splits surviving each exchange cutoff by
# constructing the exact Boolean function of the 39 support indicators.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Node { int v,l,h; };
vector<Node> nd={{0,0,0},{0,1,1}};
unordered_map<U,int> unique_node[40],memo;
U key(int x,int y){return (U(unsigned(x))<<32)|unsigned(y);}
int node(int v,int l,int h){
    if(l==h)return l;
    U k=key(l,h);
    auto& t=unique_node[v];
    auto it=t.find(k);
    if(it!=t.end())return it->second;
    if(nd.size()>=1600000)throw runtime_error("BDD node budget");
    int u=nd.size();nd.push_back({v,l,h});t.emplace(k,u);return u;
}
int either(int a,int b){
    if(!a || a==b || b==1)return b;
    if(!b || a==1)return a;
    if(a>b)swap(a,b);
    U k=key(a,b);
    auto it=memo.find(k);
    if(it!=memo.end())return it->second;
    auto d=nd[a],e=nd[b];
    int v=max(d.v,e.v);
    int l=either(d.v==v?d.l:a,e.v==v?e.l:b);
    int h=either(d.v==v?d.h:a,e.v==v?e.h:b);
    int u=node(v,l,h);
    if(memo.size()>=1000000)memo.clear();
    memo.emplace(k,u);return u;
}

U C[40][40];
unordered_map<U,U> sums;
U count_sat(int u,int n,int k){
    if(k<0 || k>n || !u)return 0;
    if(u==1)return C[n][k];
    U id=(U(u)<<12)|(n<<6)|k;
    auto it=sums.find(id);if(it!=sums.end())return it->second;
    auto d=nd[u]; assert(d.v<=n);
    U z=0;
    if(d.v<n){
        for(int i=0;i<=min(k,n-d.v);i++)
            z+=C[n-d.v][i]*count_sat(u,d.v,k-i);
    }else z=count_sat(d.l,n-1,k)+count_sat(d.h,n-1,k-1);
    sums.emplace(id,z);return z;
}
int main(int argc,char** argv){
  try{
    int K=atoi(argv[1]),Y=K+5,block=(K+1)*Y;
    vector<int>A;
    for(int i=2;i<argc;i++)A.push_back(atoi(argv[i]));
    vector<int> var={-1},d(64*block),e(d.size());
    d[0]=1;
    auto term=[&](int v,int j,bool inA,int cap,bool optional){
        int tag=(v<<2)>>j,pr[4][64],lev=0;
        if(optional){var.push_back(v);lev=var.size()-1;}
        for(int m=0;m<=cap;m++)for(int s=0;s<64;s++){
            int p=0;
            for(int i=0;i<3;i++)
                p|=((((s>>(2*i))&3)+(inA?1:-1)*m*((tag>>(2-i))&1)+4)&3)<<(2*i);
            pr[m][s]=p;
        }
        for(int s=0;s<64;s++)for(int x=0;x<=K;x++)for(int y=0;y<Y;y++){
            int i=s*block+x*Y+y,base=d[i],z=base;
            for(int m=1;m<=min(cap,inA?x:y);m++){
                int t=pr[m][s]*block+(x-(inA?m:0))*Y+y-(inA?0:m);
                z=either(z,d[t]);
            }
            e[i]=optional?node(lev,base,z):z;
        }
        d.swap(e);
    };
    for(int j=16;j>=0;j--){
        if(!j)term(0,0,false,1,false);
        for(int m=(1<<min(2,j));m<(2<<min(2,j));m++){
            int v=m<<max(0,j-2);
            bool inA=(v<=4 || find(A.begin(),A.end(),v)!=A.end());
            term(v,j,inA,v<=4?1:3,!inA);
        }
        fill(e.begin(),e.end(),0);
        for(int s=0;s<16;s++)copy_n(&d[4*s*block],block,&e[s*block]);
        d.swap(e);
    }
    assert(var.size()==40);
    for(int n=0;n<40;n++){
        C[n][0]=1;
        for(int k=1;k<=n;k++)C[n][k]=C[n-1][k-1]+C[n-1][k];
    }
    int u=0,last=0;
    cout<<"survivors";
    for(int x=0;x<=K;x++){
        u=either(u,d[x*Y+x+4]);
        U fail=C[39][18]-count_sat(u,39,18);
        cout<<" "<<fail;
        if(fail)last=u;
    }
    cout<<"\nB";
    int k=18;
    for(int n=39;n;n--){
        auto z=nd[last];
        int l=(z.v==n?z.l:last),h=(z.v==n?z.h:last);
        if(k<=n-1 && count_sat(l,n-1,k)<C[n-1][k])last=l;
        else{
            assert(k>0 && count_sat(h,n-1,k-1)<C[n-1][k-1]);
            k--;last=h;cout<<" "<<var[n];
        }
    }
    assert(!k && !last);
    cout<<"\nnodes "<<nd.size()<<"\n";
  }catch(const runtime_error& e){cout<<"incomplete "<<e.what()<<"\n";}
}
'''
def anchor_list():
    target = [sum((v >> j) & 1 for v in (1,2,3,4)) % 4 for j in range(10)]
    opts = []
    for j in range(10):
        us = [(4+i) << (j-2) for i in range(4)] if j>=2 else []
        us = [v for v in us if v>4]
        opts.append([(t,len(t),sum((v>>(j-1))&1 for v in t) if j>=1 else 0,
                      sum((v>>(j-2))&1 for v in t) if j>=2 else 0)
                     for n in range(len(us)+1) for t in combinations(us,n)])
    @lru_cache(None)
    def rec(j,k,c,d):
        if j<0: return [()] if k==c==d==0 else []
        if k<0 or k>4*(j+1): return []
        return [s+t for t,n,p,q in opts[j] if (n+c)%4==target[j]
                for s in rec(j-1,k-n,(d+p)%4,q%4)]
    return sorted(rec(9,20,0,0))

def permutation(t,sign):
    return [sum(((((s>>(2*i))&3)+sign*((t>>(2-i))&1))%4)<<(2*i)
                for i in range(3)) for s in range(64)]
minus=[permutation(t,-1) for t in range(8)]
plus=[permutation(t,1) for t in range(8)]
def indexed_check(A,B):
    a=Counter({v:3 for v in A})+Counter((1,2,3,4))
    b=Counter({v:3 for v in B})+Counter((0,))
    assert sum(a.values())==64 and sum(b.values())==55 and not (a.keys() & b.keys())
    assert all(sum(n*((v>>i)&1) for v,n in a.items())%4==0 for i in range(17))
    d=[1]+[0]*63
    e=d[:]
    for j in reversed(range(17)):
        for inside,terms in ((True,a),(False,b)):
            for v,n in terms.items():
                if max(0,v.bit_length()-1)!=j: continue
                tag=(v<<2)>>j
                p,shift=(plus[tag],64) if inside else (minus[tag],1)
                for _ in range(n):
                    d=[z | (d[k]<<shift) for z,k in zip(d,p)]
                    e=[z + (e[k]<<120) for z,k in zip(e,minus[tag])]
        d=d[::4]+[0]*48
        e=e[::4]+[0]*48
    x=next((x for x in range(52) if (d[0]>>(65*x+4))&1),52)
    n68=(e[0]>>(68*120))&((1<<120)-1)
    assert bool(n68)==(x<52)
    return x,n68

As=anchor_list()
assert len(As)==163
first=(5,7,12,14,16,20,24,32,40,64,80,96,128,160,256,320,512,640,768,896)
order=[As.index(first)]+[i for i in range(163) if As[i]!=first]
start=monotonic()
tot=Counter()
tested=0
worst=-1
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"fixed.cc"
    exe=Path(tmp)/"fixed"
    f.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    for i in order:
        A=As[i]
        for K in (5,7,10):
            remain=255-(monotonic()-start)
            if remain<3: break
            try:
                out=subprocess.check_output([str(exe),str(K),*map(str,A)],
                                            timeout=min(50,remain),text=True)
            except subprocess.TimeoutExpired:
                print("time budget at anchor",i,"cutoff",K,flush=True)
                break
            if out.startswith("incomplete"):
                print("anchor",i,"cutoff",K,out.strip(),flush=True)
                break
            ls=out.splitlines()
            counts=list(map(int,ls[0].split()[1:]))
            B=sorted(map(int,ls[1].split()[1:]))
            x,n68=indexed_check(A,B)
            assert counts==sorted(counts,reverse=True) and counts[0]==comb(39,18)
            assert (x>K) if counts[-1] else x==next(j for j,c in enumerate(counts) if not c)
            if tested<2 or x>worst:
                print("anchor",i,"cutoff",K,"exact survivors by cutoff",counts,ls[2],
                      "\nverified representative: min x",x,"indexed N68",n68,
                      "tripled A",A,"tripled B",B,
                      "singletons A=(1,2,3,4) and B=(0,)",flush=True)
            worst=max(worst,x)
            if not counts[-1]:
                for j,v in enumerate(counts):
                    tot[j]+=(comb(39,18) if j==0 else counts[j-1])-v
                tested+=1
                break
        if monotonic()-start>250 or (not tested and i==order[0]): break
print("fully resolved anchor slices",tested,"of 163; threshold splits per slice",comb(39,18),
      "exact minimum-x histogram across resolved slices",sorted(tot.items()),flush=True)
```
