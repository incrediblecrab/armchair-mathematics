```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import networkx as nx
import subprocess, shutil, time

work = Path("/tmp/ramsey25_do9xdzgr")
assert len(list(work.glob("*.done"))) == 14
pairs = list(combinations(range(5), 2))
graphs = []
for f in sorted(work.glob("*.txt")):
    for line in f.read_text().splitlines():
        tm, *m = map(int, line.split())
        g = nx.Graph()
        g.add_nodes_from(range(25))
        g.add_edges_from((20+i,20+j) for k,(i,j) in enumerate(pairs) if tm>>k&1)
        g.add_edges_from((i,20+j) for i in range(20) for j in range(5) if m[i]>>j&1)
        g.add_edges_from((i,j) for i in range(10) for j in range(10,20) if not m[i]&m[j])
        twin = {}
        for v in g:
            twin.setdefault(frozenset(g[v]), []).append(v)
        groups = list(twin.values())
        q = nx.Graph()
        q.add_nodes_from((i, {"w":len(c)}) for i,c in enumerate(groups))
        q.add_edges_from((i,j) for i,j in combinations(q,2) if g.has_edge(groups[i][0],groups[j][0]))
        for old, marks in graphs:
            if nx.is_isomorphic(q,old,node_match=lambda a,b:a["w"]==b["w"]):
                marks.append(tm)
                break
        else:
            graphs.append((q,[tm]))
print("Unmarked isomorphism types:",len(graphs), flush=True)
import math
for idx,(q,marks) in enumerate(graphs):
    w = [q.nodes[i]["w"] for i in q]
    cliques = [sorted(c) for c in nx.find_cliques(nx.complement(q)) if sum(w[i] for i in c)==10]
    def nwords(c):
        return math.factorial(10)//math.prod(math.factorial(w[i]) for i in c)
    c = min(cliques,key=lambda c:(nwords(c), c))
    print(idx,"marks",dict(Counter(marks)),"weights",w,"blue",sorted(q.edges()),
          "red 10-cliques",len(cliques),"seed",c,"seed words",nwords(c),flush=True)
    (work/f"q{idx}.in").write_text(" ".join(map(str,[len(w),*w,
        *(sum(1<<j for j in q[i]) for i in q),len(c),*c]))+"\n")

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
using namespace std;
using U=unsigned;
int k,wt[25],blue[25],remn[25],word[25],seed[10],solution[25];
long long nodes,base,limit;
bool stopped;
bool good(const int *s,int n){
    int L[25],R[25];
    fill_n(L,n,1);fill_n(R,n,1);
    for(int d=1;d<n;d++){
        for(int i=0,j=d;j<n;i++,j++){
            if((blue[s[i]]>>s[j])&1)continue;
            int a=1+L[j],b=1+R[i];
            if(a>10||b>10)return false;
            R[i]=max(R[i],a);L[j]=max(L[j],b);
        }
    }
    return true;
}
void insertat(const int *s,int n,int p,int t,int *z){
    copy_n(s,p,z);z[p]=t;copy(s+p,s+n,z+p+1);
}
bool dfs(const int *s,int n){
    if(n==25){copy_n(s,n,solution);return true;}
    if(++nodes>limit){stopped=true;return false;}
    int best=-1,nopts=99,tmp[25];U options=0;
    for(int t=0;t<k;t++)if(remn[t]){
        int first=n;
        while(first && s[first-1]!=t)--first;
        U ok=0;int cnt=0;
        for(int p=first;p<=n;p++){
            insertat(s,n,p,t,tmp);
            if(good(tmp,n+1)){ok|=1u<<p;cnt++;}
            if(cnt>nopts)break;
        }
        if(!cnt)return false;
        if(cnt<nopts || (cnt==nopts && remn[t]>remn[best])){
            best=t;nopts=cnt;options=ok;
        }
    }
    assert(best>=0);
    --remn[best];
    while(options && !stopped){
        int p=__builtin_ctz(options);options&=options-1;
        insertat(s,n,p,best,tmp);
        if(dfs(tmp,n+1))return true;
    }
    ++remn[best];return false;
}
int main(int argc,char**argv){
    limit=atoll(argv[1]);
    cin>>k;
    for(int i=0;i<k;i++){cin>>wt[i];remn[i]=wt[i];}
    for(int i=0;i<k;i++)cin>>blue[i];
    int nc;cin>>nc;int j=0;
    while(nc--){int t;cin>>t;while(remn[t]){seed[j++]=t;--remn[t];}}
    assert(j==10);sort(seed,seed+10);
    do{
        if(lexicographical_compare(seed,seed+10,make_reverse_iterator(seed+10),make_reverse_iterator(seed)))continue;
        ++base;
        if(dfs(seed,10)){
            cout<<"SAT";for(int t:solution)cout<<" "<<t;cout<<endl;return 0;
        }
        if(stopped)break;
    }while(next_permutation(seed,seed+10));
    cout<<(stopped?"UNKNOWN":"UNSAT")<<" seed orders entered "<<base<<" DFS nodes "<<nodes<<endl;
}
'''
cpp=work/"order.cpp"
cpp.write_text(src)
exe=work/"order"
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
end=time.monotonic()+250
for idx in range(len(graphs)):
    left=end-time.monotonic()
    if left<1: break
    try:
        r=subprocess.run([str(exe),"50000"],input=(work/f"q{idx}.in").read_text(),
                         capture_output=True,text=True,check=True,timeout=min(left,20))
    except subprocess.TimeoutExpired:
        print("order",idx,"TIME LIMIT",flush=True)
        continue
    ans=r.stdout.strip()
    print("order",idx,ans,flush=True)
    if ans.startswith(("UNSAT","SAT")):
        (work/f"q{idx}.result").write_text(ans+"\n")
    if ans.startswith("SAT"):break
```
