```python
from pathlib import Path
import tempfile, subprocess, shutil, time
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="ht-poly-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using Graph = vector<vector<int>>; // cyclic neighbor orders on the sphere

string rooted(const Graph &g,int x,int a,int s) {
    int id[30], q[30], anchor[30];
    fill(id,id+30,-1);
    int end=1;
    q[0]=x; anchor[x]=a; id[x]=0;
    string code;
    for(int h=0;h<end;h++) {
        int u=q[h], d=g[u].size();
        int j=find(g[u].begin(),g[u].end(),anchor[u])-g[u].begin();
        assert(j<d);
        code+=char(d);
        for(int t=0;t<d;t++,j=(j+s+d)%d) {
            int v=g[u][j];
            if(id[v]<0) {id[v]=end;q[end++]=v;anchor[v]=u;}
            code+=char(id[v]);
        }
    }
    assert(end==(int)g.size());
    return code;
}

string canonical(const Graph &g) {
    int best=2000000000;
    string ans;
    for(int x=0;x<(int)g.size();x++) {
        int d=g[x].size();
        for(int i=0;i<d;i++) for(int s:{1,-1}) {
            int a=g[x][i], b=g[x][(i+s+d)%d], c=g[x][(i-s+d)%d];
            int tag=((d*32+int(g[a].size()))*32+int(g[b].size()))*32+int(g[c].size());
            if(tag>best) continue;
            string z=rooted(g,x,a,s);
            if(tag<best || z<ans) {best=tag;ans=z;}
        }
    }
    return ans;
}

void emit_dual(const Graph &g) {
    using Face=array<int,3>;
    map<Face,int> faceid;
    vector<Face> oriented;
    for(int v=0;v<(int)g.size();v++) {
        int d=g[v].size();
        for(int i=0;i<d;i++) {
            Face f={v,g[v][i],g[v][(i+1)%d]},key=f;
            sort(key.begin(),key.end());
            if(faceid.emplace(key,oriented.size()).second) oriented.push_back(f);
        }
    }
    int n=oriented.size();
    assert(n==2*(int)g.size()-4);
    map<pair<int,int>,int> left;
    for(int i=0;i<n;i++) for(int t=0;t<3;t++)
        assert(left.emplace(make_pair(oriented[i][t],oriented[i][(t+1)%3]),i).second);
    Graph h(n);
    for(int i=0;i<n;i++) for(int t=0;t<3;t++)
        h[i].push_back(left.at({oriented[i][(t+1)%3],oriented[i][t]}));
    cout<<n;
    for(auto &row:h) for(int a:row) cout<<' '<<a;
    vector<int> reps;
    if(n==24) {
        set<string> keys;
        for(int x=0;x<n;x++) for(int j=0;j<3;j++) {
            int a=h[x][j];
            if(keys.insert(min(rooted(h,x,a,1),rooted(h,x,a,-1))).second)
                reps.push_back(3*x+j);
        }
    }
    cout<<' '<<reps.size();
    for(int m:reps) cout<<' '<<m;
    cout<<'\n';
}

int main() {
    vector<Graph> layer={{{1,2,3},{0,3,2},{0,1,3},{0,2,1}}};
    for(int n=4;n<14;n++) {
        unordered_set<string> seen;
        vector<Graph> next;
        for(const Graph &g:layer) {
            for(int v=0;v<n;v++) {
                int d=g[v].size();
                for(int k=1;k<=3 && k<d;k++) for(int st=0;st<d;st++) {
                    auto z=[&](int i){return g[v][(st+i)%d];};
                    // Contracting the inverse edge deletes the new minimum-degree
                    // vertex. Its link is a 3-, 4- or 5-gon; exterior chords cannot
                    // touch every vertex of this link (they are noncrossing).
                    int mn=30,threes=0;
                    for(int u=0;u<n;u++) {
                        int du=u==v ? d-k+2 : int(g[u].size())+(u==z(0) || u==z(k));
                        mn=min(mn,du);threes+=(du==3);
                    }
                    if(mn<k+2 || threes+(k==1)>2*(14-(n+1))) continue;
                    Graph h=g;
                    h.push_back({});
                    for(int i=0;i<=k;i++) h[n].push_back(z(i));
                    h[n].push_back(v);
                    h[v]={z(0),n};
                    for(int i=k;i<d;i++) h[v].push_back(z(i));
                    for(int i=0;i<=k;i++) {
                        auto &row=h[z(i)];
                        auto pos=find(row.begin(),row.end(),v);
                        assert(pos!=row.end());
                        if(i==0) row.insert(pos,n);
                        else if(i==k) row.insert(pos+1,n);
                        else *pos=n;
                    }
                    if(!seen.insert(canonical(h)).second) continue;
                    if(n+1>=13 && threes+(k==1)==0) emit_dual(h);
                    if(n+1<14) next.push_back(move(h));
                }
            }
        }
        layer=move(next);
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if not compiler:
    print("No C++ compiler. plantri:", shutil.which("plantri"))
else:
    subprocess.run([compiler, "-x", "c++", "-std=c++17", "-O2", "-", "-o", str(work/"gen")],
                   input=src, text=True, check=True)
    t = time.monotonic()
    with (work/"catalog").open("xb") as f:
        subprocess.run([str(work/"gen")], stdout=f, check=True, timeout=220)
    catalog = [list(map(int, line.split())) for line in (work/"catalog").read_text().splitlines()]
    counts = Counter(r[0] for r in catalog)
    print("Intact counts:", counts, "order-24 directed-mark orbits:",
          sum(r[73] for r in catalog if r[0]==24), "generation seconds:", round(time.monotonic()-t,2),
          flush=True)
    assert counts[22]==525

    lpcode = r'''
import math
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

def maximal_masks(adj):
    n=len(adj); allv=(1<<n)-1
    comp=[allv ^ ((1<<i)|a) for i,a in enumerate(adj)]
    out=[]
    def visit(r,p,x):
        if not p:
            if not x: out.append(r)
            return
        ux=(p|x)&-(p|x)
        todo=p & ~comp[ux.bit_length()-1]
        while todo:
            b=todo & -todo; todo-=b
            c=comp[b.bit_length()-1]
            visit(r|b,p&c,x&c)
            p-=b; x|=b
    visit(0,allv,0)
    return out

def integerize(values,limit):
    f=[F(float(v)).limit_denominator(limit) for v in values]
    d=math.lcm(*(v.denominator for v in f))
    return [v.numerator*(d//v.denominator) for v in f],d

def exact_lp(adj):
    masks=maximal_masks(adj); n=len(adj)
    B=((np.asarray(masks,dtype=np.int64)[:,None]>>np.arange(n))&1).astype(np.int8)
    res=linprog(np.ones(len(masks)), A_ub=-B.T, b_ub=-np.ones(n),method='highs-ds')
    if not res.success: raise RuntimeError(res.message)
    ix=np.flatnonzero(res.x>1e-10)
    for lim in (10000,1000000,100000000):
        z,d=integerize(res.x[ix],lim)
        w,e=integerize(-res.ineqlin.marginals,lim)
        if min(z+w)<0 or sum(w)*d!=sum(z)*e: continue
        dt=np.int64 if max(sum(z),sum(w),d,e)<2**62 else object
        if min(B[ix].T@np.array(z,dtype=dt))<d or max(B@np.array(w,dtype=dt))>e: continue
        return F(sum(w),e),max(m.bit_count() for m in masks),(w,e),([(masks[i],j) for i,j in zip(ix,z)],d)
    raise ArithmeticError("No matching exact certificates",adj)

def verify_positive(adj,w):
    @lru_cache(None)
    def mw(s):
        if not s: return 0
        b=s&-s; i=b.bit_length()-1
        return max(mw(s^b),w[i]+mw((s^b)&~adj[i]))
    A=mw((1<<len(adj))-1)
    assert 3*sum(w)>8*A
    return dict(edges=[(i,j) for i,a in enumerate(adj) for j in range(i) if a>>j&1],
                weights=w,W=sum(w),A=A,D=3*sum(w)-8*A)

def parse(row):
    n=row[0]
    rot=[row[1+3*i:4+3*i] for i in range(n)]
    adj=[sum(1<<j for j in nb) for nb in rot]
    assert all(len(set(nb))==3 and i not in nb and
               all(adj[j]>>i&1 and not (adj[j]&adj[i]) for j in nb)
               for i,nb in enumerate(rot))
    marks=row[2+3*n:]
    assert len(marks)==row[1+3*n]
    return rot,adj,marks
'''
    (work/"exact.py").write_text(lpcode)
    exec(lpcode)
    hist=Counter(); alphas=Counter(); best={}
    for i,r in enumerate(catalog):
        rot,adj,marks=parse(r)
        q,alpha,(w,e),cover=exact_lp(adj)
        n=len(adj); hist[n,q]+=1; alphas[n,alpha]+=1
        if n not in best or q>best[n][0]: best[n]=(q,i)
        if 3*q>8:
            print("VIOLATION:",verify_positive(adj,w),flush=True)
            break
    print("Intact exact LP histogram:", sorted((n,str(q),c) for (n,q),c in hist.items()))
    print("Independence numbers:",sorted(alphas.items()),"maximizers (q,catalog index):",best)
```
