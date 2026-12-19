```python
from itertools import combinations
from pathlib import Path
import math, shutil, subprocess, tempfile, time

jobs = {
    4: ([5,4,1,4,1,5,4,1], [0,1,2]),
    5: ([5,4,1,4,2,4,4,1], [0,1,2]),
    6: ([5,4,1,4,3,3,4,1], [0,1,2]),
    7: ([5,4,1,4,4,2,4,1], [0,1,2]),
    8: ([4,4,2,5,2,3,4,1], [1,3,7]),
    9: ([4,4,2,4,2,4,4,1], [0,1,2]),
    10: ([5,1,4,1,4,5,2,3], [0,1,2]),
    11: ([5,2,3,1,4,5,3,2], [3,4,5]),
}
adj1 = [56,112,168,69,131,7,138,84]
adj2 = [56,104,224,131,193,7,22,28]

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int K=8;
int remn[K], blue[K], seed[10], solution[25];
uint64_t nodes=0, dead=0, base=0;

// L[j] and R[i] are the longest inward traversals starting at the
// indicated endpoint, using an edge strictly shorter than the current gap.
bool good(const int *s,int n){
    int L[25],R[25];fill_n(L,n,1);fill_n(R,n,1);
    for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
        if((blue[s[i]]>>s[j])&1)continue;
        int a=1+L[j], b=1+R[i];
        if(a>10||b>10)return false;
        R[i]=max(R[i],a);L[j]=max(L[j],b);
    }
    return true;
}
void insertat(const int*s,int n,int p,int t,int *z){
    copy_n(s,p,z);z[p]=t;copy(s+p,s+n,z+p+1);
}
bool dfs(const int*s,int n){
    if(n==25){copy_n(s,n,solution);return true;}
    ++nodes;
    int best=-1,nopts=99,tmp[25];unsigned opts=0;
    for(int t=0;t<K;t++)if(remn[t]){
        int first=n;
        while(first && s[first-1]!=t)--first;
        unsigned allowed=0;int cnt=0;
        for(int p=first;p<=n;p++){
            insertat(s,n,p,t,tmp);
            if(good(tmp,n+1)){allowed|=1u<<p;cnt++;}
            if(cnt>nopts)break;
        }
        if(!cnt){++dead;return false;}
        if(cnt<nopts || (cnt==nopts && remn[t]>remn[best])){
            best=t;nopts=cnt;opts=allowed;
        }
    }
    assert(best>=0);
    --remn[best];
    while(opts){
        int p=__builtin_ctz(opts);opts&=opts-1;
        insertat(s,n,p,best,tmp);
        if(dfs(tmp,n+1))return true;
    }
    ++remn[best];
    return false;
}
int main(){
    for(int &x:remn)cin>>x;
    for(int &x:blue)cin>>x;
    int nc;cin>>nc;int j=0;
    while(nc--){
        int t;cin>>t;
        while(remn[t]){seed[j++]=t;--remn[t];}
    }
    assert(j==10);sort(seed,seed+10);
    do{
        if(lexicographical_compare(seed,seed+10,make_reverse_iterator(seed+10),make_reverse_iterator(seed)))continue;
        ++base;
        if(dfs(seed,10)){
            cout<<"SAT";for(int t:solution)cout<<" "<<t;cout<<endl;return 0;
        }
        if(base%200==0)cout<<"prefix "<<base<<" nodes "<<nodes<<endl;
    }while(next_permutation(seed,seed+10));
    cout<<"UNSAT "<<base<<" "<<nodes<<" "<<dead<<endl;
}
'''
def verify(word, weights, adj):
    assert [word.count(t) for t in range(8)] == weights
    def blue(i,j):
        return (adj[word[i]] >> word[j]) & 1
    mask = sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(25),2)))
    tri = sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(25),3))
    traversals = [[0,10,1,9,2,8,3,7,4,6,5], [10,0,9,1,8,2,7,3,6,4,5]]
    counts = [0,0]
    for sub in combinations(range(25),11):
        for d,tr in enumerate(traversals):
            counts[d] += not any(blue(sub[i],sub[j]) for i,j in zip(tr,tr[1:]))
    print("CERTIFICATE",hex(mask),"blue edges",mask.bit_count(),"triangles",tri,
          "red counts",counts,"eleven-subsets",math.comb(25,11),flush=True)
    assert tri == 0 and counts == [0,0]

deadline = time.monotonic()+280
with tempfile.TemporaryDirectory(prefix="mask25_orders_") as folder:
    p=Path(folder)
    (p/"order.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",
                    str(p/"order.cpp"),"-o",str(p/"order")],check=True)
    for idx,(w,c) in jobs.items():
        adj=adj1 if idx<10 else adj2
        assert sum(w)==25 and sum(w[t] for t in c)==10
        assert not any((adj[t]>>u)&1 for t in c for u in c)
        mult=math.factorial(10)//math.prod(math.factorial(w[t]) for t in c)
        pal=0 if any(w[t]%2 for t in c) else math.factorial(5)//math.prod(math.factorial(w[t]//2) for t in c)
        expected=(mult+pal)//2
        print("id",idx,"expected seed orbits",expected,flush=True)
        left=deadline-time.monotonic()
        if left<=0:break
        try:
            r=subprocess.run([str(p/"order")],input=" ".join(map(str,[*w,*adj,len(c),*c])),
                             text=True,capture_output=True,check=True,timeout=left)
        except subprocess.TimeoutExpired as e:
            print("INCOMPLETE",idx,(e.stdout or b"").decode(),flush=True)
            break
        last=r.stdout.splitlines()[-1]
        print("id",idx,last,"(seed orbits, DFS nodes, zero-option leaves)",flush=True)
        fields=last.split()
        if fields[0]=="SAT":
            verify(list(map(int,fields[1:])),w,adj)
            break
        assert fields[0]=="UNSAT" and int(fields[1])==expected
```
