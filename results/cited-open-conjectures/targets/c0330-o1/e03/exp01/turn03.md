```python
from pathlib import Path
from collections import Counter
import subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

work = Path("/home/runner/work/_temp/w/m611_root_gy14g1m0")
assert all((work / f"d{d}.txt").is_file() for d in (8, 9))

# For each root repair, enumerate the actual path and centers, leaving
# exactly five outsiders. Keep the inclusion-minimal sets of G[A] edges
# sufficient for a witness. x cannot be a center: even after repair its
# degree is s+r+1 < s+5. Every center therefore lies in W or is a itself.
src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
struct Search {
    int d,w,s,n,x,bmax,root,pos;
    U H[24]{}, row[10]{}, inc[10]{}, cost[24][24]{}, g[24]{}, cc[24]{};
    bool ac;
    unordered_set<U> seen;
    bool budget(U m){
        int left=bmax-pc(m), deficit=0;
        if(left<0)return false;
        for(int i=0;i<d;i++)deficit+=max(0,pc(row[i])-pc(m&inc[i]));
        return deficit<=2*left;
    }
    void dfs(int step,int last,U unused,U need,bool used){
        if(step==5){
            if(used && budget(need))seen.insert(need);
            return;
        }
        if(step==5-pos)last=x;
        U options=unused&g[last];
        while(options){
            int v=idx(options); options&=options-1;
            bool nextused=used || (last==x && v==root);
            if(!nextused && v==root)continue;
            U nm=need|cost[last][v]|cc[v];
            if(pc(nm)<=bmax)
                dfs(step+1,v,unused^bit(v),nm,nextused);
        }
    }
    vector<U> get(int a){
        root=a; seen.clear();
        U all=bit(n)-1;
        for(int v=0;v<n;v++)g[v]=all^bit(v);
        auto del=[&](int i,int j){g[i]&=~bit(j);g[j]&=~bit(i);};
        for(int i=0;i<d;i++){
            if(i!=a)del(i,x);
            for(int j=0;j<w;j++)if(row[i]&bit(j))del(i,d+1+j);
        }
        for(int i=0;i<w;i++)for(int j=0;j<i;j++)
            if(H[i]&bit(j))del(d+1+i,d+1+j);
        for(int aa=0;aa<=int(a>=0);aa++){
            ac=aa;
            for(U t=0;t<bit(w) && !seen.count(0);t++){
                if(pc(t)+aa!=s)continue;
                U C=(t<<(d+1)) | (aa?bit(a):0);
                U pool=all^C;
                bool clique=true;
                for(U z=C;z;z&=z-1){
                    int v=idx(z);
                    if((C^bit(v))&~g[v]){clique=false;break;}
                    pool&=g[v];
                }
                if(!clique || !(pool&bit(x)) || pc(pool)<6)continue;
                if(a>=0 && !aa && !(pool&bit(a)))continue;
                for(int v=0;v<n;v++)cc[v]=aa?cost[a][v]:0;
                // Reverse paths if needed so x occupies position 0,1,2.
                // Grow to its right first, then from x to its left.
                for(pos=0;pos<=2;pos++)dfs(0,x,pool^bit(x),0,a<0 || aa);
            }
        }
        vector<U> ret;
        for(U m:seen){
            bool minimal=true;
            if(m)for(U t=(m-1)&m;;t=(t-1)&m){
                if(seen.count(t)){minimal=false;break;}
                if(!t)break;
            }
            if(minimal)ret.push_back(m);
        }
        sort(ret.begin(),ret.end());
        return ret;
    }
    void run(istream& in,ostream& out){
        s=w-(10-d);n=d+w+1;x=d;
        assert(s>=4 && n==s+11 && n<24);
        for(int j=0;j<w;j++)in>>H[j];
        for(int i=0;i<d;i++)in>>row[i];
        int k=0;
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){
            cost[i][j]=cost[j][i]=bit(k);
            inc[i]|=bit(k);inc[j]|=bit(k++);
        }
        for(int a=-1;a<d;a++){
            auto masks=get(a);
            out<<masks.size();
            for(auto m:masks)out<<' '<<m;
            out<<'\n';
        }
    }
};
int main(int argc,char**argv){
    int d=stoi(argv[1]);
    ifstream in(argv[2]);ofstream out(argv[3]);
    int w,b;
    while(in>>w>>b){Search z;z.d=d;z.w=w;z.bmax=b;z.run(in,out);}
}
"""
(work/"rootmasks.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(work/"rootmasks.cpp"),"-o",str(work/"rootmasks")],check=True)

def setbits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

for d in (9,8):
    pro=work/f"d{d}.txt"
    tab=work/f"root{d}.txt"
    subprocess.run([str(work/"rootmasks"),str(d),str(pro),str(tab)],check=True)
    stats=Counter()
    left=[]
    pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
    with tab.open() as f:
        for p,line in enumerate(pro.read_text().splitlines()):
            w,b,*data=map(int,line.split())
            rows=data[w:]
            masks=[]
            for _ in range(d+1):
                k,*ms=map(int,f.readline().split())
                assert k==len(ms)
                masks.append(ms)
            stats["profiles"]+=1
            if any(not ms for ms in masks[1:]):
                stats["one root edge has no budget-feasible witness"]+=1
                continue
            if 0 in masks[0]:
                stats["unavoidable original target through root"]+=1
                continue
            pool=IDPool(start_from=len(pairs)+1)
            cnf=CardEnc.atmost(list(range(1,len(pairs)+1)),b,vpool=pool,encoding=EncType.seqcounter).clauses
            for i,r in enumerate(rows):
                adj=[j+1 for j,e in enumerate(pairs) if i in e]
                cnf.extend(CardEnc.atleast(adj,r.bit_count(),vpool=pool,encoding=EncType.seqcounter).clauses)
            for m in masks[0]:
                cnf.append([-1-i for i in setbits(m)])
            cache={}
            for ms in masks[1:]:
                if 0 in ms: continue
                choices=[]
                for m in ms:
                    if m not in cache:
                        edges=[1+i for i in setbits(m)]
                        if len(edges)==1:
                            cache[m]=edges[0]
                        else:
                            v=pool.id()
                            cnf.extend([[-v,e] for e in edges])
                            cache[m]=v
                    choices.append(cache[m])
                cnf.append(choices)
            with Solver(name="g4",bootstrap_with=cnf) as solver:
                if solver.solve():
                    left.append(p)
                    stats["joint root tests feasible"]+=1
                else:
                    stats["joint root tests UNSAT"]+=1
    (work/f"left{d}.txt").write_text(" ".join(map(str,left)))
    print("degree",d,dict(stats),"surviving profile IDs",left,flush=True)
```
