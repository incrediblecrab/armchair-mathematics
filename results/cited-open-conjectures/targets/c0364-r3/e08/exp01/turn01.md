```python
from pathlib import Path
import tempfile, subprocess, shutil
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

work = Path(tempfile.mkdtemp(prefix="ktt_conjugates_"))
print("workspace", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Hit {int n=0; array<U,3> t{};};
struct Group {int id=-1, mult=0; string mu,a,v; array<U,3> t; bool col;};
map<string,vector<Group>> cache;
ofstream groups("groups.txt"), lines("collinear.txt");
int nextid=0; long long instances=0;
string digits(const vector<int>& x) {
    string s; for(int a:x) if(a) s+=char('0'+a); return s;
}
vector<Group> build(const string& s) {
    vector<int> row,right,above;
    array<int,7> last; last.fill(-1);
    for(int r=0;r<int(s.size())/2;r++) {
        int a=s[2*r]-'0', v=s[2*r+1]-'0', prev=-1;
        for(int j=v;j>a;j--) {
            int k=row.size(); row.push_back(r); right.push_back(prev);
            above.push_back(last[j]); last[j]=k; prev=k;
        }
    }
    const int m=row.size();
    map<U,Hit> hits;
    int used[16]{}, w[16]{};
    auto dfs=[&](auto&& self,int k,U cont,U tab)->void {
        if(k==m) {
            Hit& h=hits[cont]; if(h.n<3) h.t[h.n]=tab;
            if(h.n<4) ++h.n;
            return;
        }
        int lo=above[k]<0?1:1+w[above[k]];
        int hi=right[k]<0?row[k]+1:w[right[k]];
        for(int j=lo;j<=hi;j++) {
            if(j>1 && used[j]>=used[j-1]) continue;
            w[k]=j; ++used[j];
            self(self,k+1,cont+(U(1)<<(4*(j-1))),tab|(U(j)<<(4*k)));
            --used[j];
        }
    };
    dfs(dfs,0,0,0);
    vector<Group> out;
    for(auto& kv:hits) if(kv.second.n==3) {
        Group g{}; U c=kv.first;
        while(c) {g.mu+=char('0'+(c&15)); c>>=4;}
        g.t=kv.second.t; g.col=false;
        for(int mid=0;mid<3;mid++) {
            int d[14][15]{};
            for(int i=0;i<3;i++) for(int k=0;k<m;k++)
                d[row[k]][(g.t[i]>>(4*k))&15]+=(i==mid?2:-1);
            bool ok=true; for(auto& rr:d) for(int x:rr) if(x) ok=false;
            if(ok) g.col=true;
        }
        out.push_back(g);
    }
    return out;
}
void scan(const vector<int>& v) {
    int n=v.size(), N=0; for(int x:v) N+=x;
    string vs=digits(v); vector<int> a(n);
    auto rec=[&](auto&& self,int i,int prev,int m)->void {
        if(m>N/2) return;
        if(i<n) {
            for(int b=min(prev,v[i]);b>=0;b--) {
                a[i]=b; self(self,i+1,b,m+v[i]-b);
            }
            return;
        }
        if(!m) return;
        int mask=0; for(int r=0;r<n;r++)
            mask|=(1<<v[r])-(1<<a[r]);
        int p[7]{}; for(int j=1;j<=6;j++) p[j]=p[j-1]+((mask>>(j-1))&1);
        string s;
        for(int r=0;r<n;r++) if(v[r]>a[r]) {
            s+=char('0'+p[a[r]]); s+=char('0'+p[v[r]]);
        }
        auto it=cache.find(s);
        if(it==cache.end()) it=cache.emplace(s,build(s)).first;
        string as=digits(a);
        for(auto& g:it->second) {
            if(2*m==N && as<g.mu) continue;
            if(!g.mult) {g.id=nextid++; g.a=as; g.v=vs;}
            ++g.mult; ++instances;
            if(g.col) lines<<g.id<<' '<<as<<' '<<g.mu<<' '<<vs<<'\n';
        }
    };
    rec(rec,0,6,0);
}
int main() {
    for(int h:{5,6}) {
        vector<int> q(h);
        auto rec=[&](auto&& self,int i,int prev,int left)->void {
            if(i==h) {
                vector<int> v(q[0]);
                for(int b:q) for(int j=0;j<b;j++) ++v[j];
                scan(v); return;
            }
            for(int b=(i==0?9:1);b<=min(prev,left-(h-i-1));b++) {
                q[i]=b; self(self,i+1,b,left-b);
            }
        };
        rec(rec,0,26,26);
    }
    for(auto& kv:cache) for(auto& g:kv.second) if(g.mult)
        groups<<g.id<<' '<<g.mult<<' '<<kv.first<<' '<<g.mu<<' '
              <<g.a<<' '<<g.v<<' '<<g.t[0]<<' '<<g.t[1]<<' '<<g.t[2]<<'\n';
    cout<<"base-three instances "<<instances<<", normalized groups "<<nextid
        <<", normalized shapes scanned "<<cache.size()<<endl;
}
'''
(work/"scan.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", "scan.cpp", "-o", "scan"], cwd=work, check=True)
subprocess.run([str(work/"scan")], cwd=work, check=True)
gs = {int(z[0]): z for z in (line.split() for line in (work/"groups.txt").read_text().splitlines())}
cases = [line.split() for line in (work/"collinear.txt").read_text().splitlines()]
print("collinear instances", len(cases), "groups", len(set(z[0] for z in cases)), flush=True)

def unpack(s):
    return tuple(map(int,s))

def count(a, mu, v, M):
    a = tuple(x*M for x in a) + (0,)*(len(v)-len(a))
    v = tuple(x*M for x in v)
    mu = tuple(x*M for x in mu)
    cells = [(r,j) for r in range(len(v)) for j in range(v[r],a[r],-1)]
    pos = {p:i for i,p in enumerate(cells)}
    nb = [(pos.get((r-1,j),-1),pos.get((r,j+1),-1),min(r+1,len(mu))) for r,j in cells]
    used = [0]*len(mu); word = [0]*len(cells)
    def visit(i):
        if i==len(cells): return 1
        above,right,hi=nb[i]
        lo=word[above]+1 if above>=0 else 0
        if right>=0: hi=min(hi,word[right]+1)
        total=0
        for j in range(lo,hi):
            if used[j]==mu[j] or (j and used[j]==used[j-1]): continue
            used[j]+=1; word[i]=j
            total+=visit(i+1)
            used[j]-=1
        return total
    return visit(0)

def tight_matrix(a,mu,v,ts):
    n=len(v); a=a+(0,)*(n-len(a))
    pts=[(i,j) for j in range(n+1) for i in range(j+1)]
    inside={p:k for k,p in enumerate((p for p in pts if 0<p[0]<p[1]<n))}
    hh=[]
    for t in ts:
        x=np.zeros((n,n),dtype=int)
        for r in range(n):
            for _ in range(v[r]-a[r]):
                x[r,(t&15)-1]+=1; t>>=4
        assert t==0 and tuple(x.sum(0)[:len(mu)])==mu
        hh.append({(i,j):sum(a[:j])+int(x[:j,:i].sum()) for i,j in pts})
    H={p:sum(h[p] for h in hh) for p in pts}
    B=[]
    for (i,j) in pts:
        for (u,y),(w,z) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
            pp=((i+u,j+y),(i+w,j+z),(i,j),(i+u+w,j+y+z))
            if not all(p in H for p in pp): continue
            sg=(1,1,-1,-1)
            sl=[sum(c*h[p] for c,p in zip(sg,pp)) for h in hh]
            assert min(sl)>=0
            if sum(sl)==0:
                row=np.zeros(len(inside),dtype=int)
                for c,p in zip(sg,pp):
                    if p in inside: row[inside[p]]+=c
                B.append(row)
    return np.array(B), H

def modrank(B,p=1009):
    A=B.copy()%p; k=0
    for j in range(A.shape[1]):
        choices=np.flatnonzero(A[k:,j])
        if not len(choices): continue
        i=k+choices[0]; A[[i,k]]=A[[k,i]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
    return k

def posdep(B):
    res=linprog(np.ones(len(B)),A_eq=B.T,b_eq=np.zeros(B.shape[1]),
                bounds=(1,None),method="highs")
    if not res.success: return None
    y=[Fraction(float(x)).limit_denominator(100000) for x in res.x]
    den=lcm(*(q.denominator for q in y))
    yy=np.array([int(q*den) for q in y],dtype=object)
    if min(yy)>0 and all(B.T.astype(object)@yy==0):
        return int(max(yy))
    return None

hist=Counter()
for gid,aa,mm,vv in cases:
    a,mu,v=map(unpack,(aa,mm,vv))
    c2=count(a,mu,v,2); hist[c2]+=1
    if c2!=5: continue
    ts=list(map(int,gs[int(gid)][6:9]))
    B,H=tight_matrix(a,mu,v,ts)
    r=modrank(B); ymax=posdep(B)
    print("conjugate",aa,mm,vv,"C(2)",c2,"C(3)",count(a,mu,v,3),
          "tight rows",len(B),"interiors",B.shape[1],"rank lower bound",r,
          "verified positive integer dual max",ymax,flush=True)
print("collinear C(2) distribution",dict(hist))
```
