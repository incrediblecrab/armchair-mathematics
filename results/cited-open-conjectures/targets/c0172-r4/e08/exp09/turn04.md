```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Whole-core XOR count, without half tables. Pin vertex 0 to color 0.
# On a rainbow face (0,x,y), fixing colors x=1,y=2 costs a factor of six.
cpp = r'''
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
int main() {
    int n,m,x,y;
    while(cin>>n>>m>>x>>y) {
        vector<int> ord(n),pos(n);
        for(int i=0;i<n;++i){cin>>ord[i];pos[ord[i]]=i;}
        vector<vector<uint32_t>> last(n);
        for(int j=0;j<m;++j){
            uint32_t s;cin>>s;
            int k=0;
            for(int v=0;v<n;++v) if((s>>v)&1u) k=max(k,pos[v]);
            last[k].push_back(s);
        }
        vector<uint32_t> A,B;
        vector<uint64_t> C((uint32_t(1)<<(n-1))/64);
        uint64_t nc=0;
        function<void(int,uint32_t)> visit=[&](int i,uint32_t t){
            if(i==n){
                int type=((t>>x)&1u)+2*((t>>y)&1u);
                if(type==1) A.push_back(t);
                else if(type==2) B.push_back(t);
                else if(type==3){ C[t>>7]|=uint64_t(1)<<((t>>1)&63);++nc; }
                else exit(2);
                return;
            }
            int v=ord[i];
            for(int b=0;b<=int(v!=0);++b){
                uint32_t z=t|(uint32_t(b)<<v);
                bool ok=true;
                for(uint32_t s:last[i]){
                    uint32_t w=z&s;
                    if(w==0||w==s){ok=false;break;}
                }
                if(ok) visit(i+1,z);
            }
        };
        visit(0,0);
        uint64_t hits=0;
        uint32_t wa=0,wb=0;
        for(uint32_t a:A) for(uint32_t b:B){
            uint32_t t=a^b;
            if((C[t>>7]>>((t>>1)&63))&1u){
                if(!hits){wa=a;wb=b;}
                ++hits;
            }
        }
        cout<<A.size()+B.size()+nc<<" "<<hits*6<<" "<<wa<<" "<<wb<<endl;
    }
}
'''

with TemporaryDirectory() as td:
    src,exe=Path(td)/'whole.cpp',Path(td)/'whole'
    src.write_text(cpp)
    subprocess.run(['c++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    for mode,s in [('path',4),('cut',8)]:
        X=list(range(17))
        Y=[i if i<s else 17+i-s for i in X]
        n=34-s
        F=set()
        order=[0]
        for h in (X,Y):
            for i in range(8):
                j=(i+1)%8
                for f in [(i,j,8+i),(j,8+i,8+j),(16,8+i,8+j)]:
                    if mode=='cut' and {0,1}<=set(f):
                        continue
                    F.add(tuple(sorted(h[v] for v in f)))
            for v in [16,*(v for i in range(8) for v in (8+i,i))]:
                if h[v] not in order:
                    order.append(h[v])
        E={e for f in F for e in combinations(f,2)}
        N=[{w for w in range(n) if tuple(sorted((v,w))) in E} for v in range(n)]
        assert len(order)==n and min(map(len,N))>=3
        _,x,y=min(f for f in F if 0 in f)
        for universal in [False,True]:
            groups={frozenset(f) for f in F}
            if universal:
                groups.update(map(frozenset,N))
            masks=sorted(sum(1<<v for v in g) for g in groups)
            data=f'{n} {len(masks)} {x} {y}\n'+' '.join(map(str,order+masks))+'\n'
            size,count,a,b=map(int,subprocess.check_output([str(exe)],input=data,text=True).split())
            expected=({'path':(143040,21492),'cut':(7926,2604)}[mode])[universal]
            assert count==expected
            c=[((a>>v)&1)+2*((b>>v)&1) for v in range(n)]
            assert (c[0],c[x],c[y])==(0,1,2)
            assert all(len({c[v] for v in f})==3 for f in F)
            sees=[len({c[w] for w in N[v]}) for v in range(n)]
            if universal:
                assert all(k>=min(3,len(N[v])) for v,k in enumerate(sees))
            print(mode,'universal' if universal else 'all-marked',
                  '|B|',size,'pinned',count,flush=True)
            if universal:
                print('explicit universal coloring in local rim, inner, hub order:',
                      *(''.join(str(c[v]) for v in h) for h in (X,Y)),
                      'core neighbor-color counts',dict(sorted(Counter(sees).items())),flush=True)
```
