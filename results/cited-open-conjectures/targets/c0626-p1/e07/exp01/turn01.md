```python
import os, subprocess, tempfile, pathlib, shutil, zlib, base64, hashlib
from collections import Counter

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

using W = pair<unsigned,unsigned>; // masks of coefficients 1 and 2
int d,m,N,p3[12],pc[2048],digsum[6561],sortedtrits[12][12][12];
vector<array<int,8>> digits;
vector<int> points;
vector<vector<unsigned short>> addtab;
set<string> seen[12];
long long generated[12],kept,full;
map<int,int> holemin;
int neg(int x) {
    int y=0;
    for(int i=0;i<d;i++) y+=((3-digits[x][i])%3)*p3[i];
    return y;
}

// A partition cell may be closed once its columns in the kernel generator
// are identical. Otherwise split by a word, branching on invariant ties.
string canon(const vector<W>& C,const vector<unsigned>& part,int n,int t) {
    unsigned active=0;
    for(unsigned a:part) if(a&(a-1)) {
        for(int j=0;j<t;j++) {
            auto [u,v]=C[p3[j]];
            if(((a&u) && (a&u)!=a) || ((a&v) && (a&v)!=a)) {active|=a;break;}
        }
    }
    if(!active) {
        vector<int> col;
        for(unsigned a:part) while(a) {col.push_back(__builtin_ctz(a));a&=a-1;}
        int mat[11][11]={};
        for(int j=0;j<t;j++) {
            auto [u,v]=C[p3[j]];
            for(int i=0;i<n;i++) mat[j][i]=((u>>col[i])&1)+2*((v>>col[i])&1);
        }
        int r=0;
        for(int i=0;i<n && r<t;i++) {
            int k=r;while(k<t && !mat[k][i]) ++k;
            if(k==t) continue;
            for(int h=0;h<n;h++) swap(mat[r][h],mat[k][h]);
            int a=mat[r][i];
            for(int h=0;h<n;h++) mat[r][h]=mat[r][h]*a%3;
            for(int l=0;l<t;l++) if(l!=r && mat[l][i]) {
                int b=3-mat[l][i];
                for(int h=0;h<n;h++) mat[l][h]=(mat[l][h]+b*mat[r][h])%3;
            }
            ++r;
        }
        assert(r==t);
        string s;
        for(int j=0;j<t;j++) for(int i=0;i<n;i++) s+=char('0'+mat[j][i]);
        return s;
    }
    map<int,vector<int>> buckets;
    for(int k=1;k<(int)C.size();k++) {
        auto [u,v]=C[k];
        int key=0; bool splits=false;
        for(unsigned a:part) {
            int l=pc[a],b=pc[a&u],c=pc[a&v];
            if(b && b<l) splits=true;
            if(c && c<l) splits=true;
            key=key*p3[l]+sortedtrits[l][b][c];
        }
        if(splits) buckets[key].push_back(k);
    }
    assert(!buckets.empty());
    auto best=buckets.begin();
    for(auto it=buckets.begin();it!=buckets.end();++it)
        if(it->second.size()<best->second.size()) best=it;
    string ans; bool first=true;
    for(int k:best->second) {
        auto [u,v]=C[k]; vector<unsigned> q;
        for(unsigned a:part) for(unsigned b:{a&~(u|v),a&u,a&v}) if(b) q.push_back(b);
        string s=canon(C,q,n,t);
        if(first || s<ans) ans=s;
        first=false;
    }
    return ans;
}
W plusw(W a,W b,unsigned mask) {
    unsigned z=mask&~(a.first|a.second),w=mask&~(b.first|b.second);
    return {(z&b.first)|(a.first&w)|(a.second&b.second),
            (z&b.second)|(a.second&w)|(a.first&b.first)};
}

void finish(const vector<int>& P) {
    ++kept;
    vector<unsigned> dp(N),nd(N); dp[0]=1;
    for(int a:P) {
        int x=a%N;
        for(int k=0;k<2;k++) {
            for(int g=0;g<N;g++) nd[addtab[x][g]]=dp[addtab[x][g]]|(dp[g]<<1);
            dp.swap(nd);
        }
    }
    assert(!(dp[0]&(1u<<15)));
    if(d==7) {
        for(int j=1;j<=7;j++) {
            int holes=0;
            for(auto v:dp) if(!(v&(1u<<(15-j)))) ++holes;
            // Keep j-1 points fixed, or use complements and keep 6-j fixed.
            int req=j==7?1:max(8-j,j+1);
            if(holes<req) {++holemin[j];return;}
        }
    }
    ++full;
    cout<<"C "<<d;
    for(int x:P) cout<<" "<<(x%N);
    cout<<'\n';
}

void dfs(vector<int>& P,const vector<W>& C,bool repeated) {
    int n=P.size(),t=n-m;
    if(n==11) {finish(P);return;}
    vector<pair<int,int>> eq;
    for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) {
        bool ok=true;
        for(int k=m;k<n;k++) if(digits[P[k]][i]!=digits[P[k]][j]) {ok=false;break;}
        if(ok) eq.emplace_back(i,j);
    }
    for(int x:points) {
        bool ok=true;
        for(auto [i,j]:eq) if(digits[x][i]>digits[x][j]) {ok=false;break;}
        if(!ok) continue;
        int copies=count(P.begin(),P.end(),x);
        if(copies && repeated) continue;
        for(int i=0;i<n && ok;i++) for(int j=i+1;j<n;j++)
            if(P[i]!=P[j] && addtab[P[i]%N][P[j]%N]==neg(x%N)) {ok=false;break;}
        if(!ok) continue;
        unsigned a=1u<<n,b=0,mask=(1u<<(n+1))-1;
        for(int i=0;i<m;i++) {
            if(digits[x][i]==1) b|=1u<<i;
            if(digits[x][i]==2) a|=1u<<i;
        }
        vector<W> E=C;E.reserve(3*C.size());
        for(W row:{W{a,b},W{b,a}}) {
            for(auto v:C) {
                W h=plusw(v,row,mask);
                if(pc[h.first]+2*pc[h.second]==15) {ok=false;break;}
                E.push_back(h);
            }
            if(!ok) break;
        }
        if(!ok) continue;
        ++generated[n+1];
        string key=canon(E,{mask},n+1,t+1);
        if(!seen[n+1].insert(key).second) continue;
        P.push_back(x);dfs(P,E,repeated||copies);P.pop_back();
    }
}

int main() {
    p3[0]=1;for(int i=1;i<=11;i++) p3[i]=3*p3[i-1];
    // pc is indexed by masks of at most 11 coordinates.
    for(int i=0;i<2048;i++) pc[i]=__builtin_popcount(i);
    for(int l=1;l<=11;l++) for(int a=0;a<=l;a++) for(int b=0;b<=l-a;b++) {
        int k=0;for(int i=0;i<a;i++) k=3*k+1;
        for(int i=0;i<b;i++) k=3*k+2;
        sortedtrits[l][a][b]=k;
    }
    for(d=1;d<=7;d++) {
        m=d+1;N=p3[d];int B=p3[m];
        points.clear();digits.assign(B,{});
        for(int x=0;x<B;x++) {
            int y=x,s=0;
            for(int i=0;i<m;i++) {digits[x][i]=y%3;s+=y%3;y/=3;}
            if(s%3==1) points.push_back(x);
        }
        addtab.assign(N,vector<unsigned short>(N));
        for(int i=0;i<N;i++) for(int j=0;j<N;j++) {
            int z=0;
            for(int k=0;k<d;k++) z+=p3[k]*((digits[i][k]+digits[j][k])%3);
            addtab[i][j]=z;
        }
        vector<int> P;for(int i=0;i<m;i++) P.push_back(p3[i]);
        for(auto &s:seen) s.clear();
        fill(generated,generated+12,0);kept=full=0;holemin.clear();
        dfs(P,{{0,0}},false);
        cout<<"rank "<<d<<" prefix-orbits";
        for(int i=m+1;i<=11;i++) cout<<" "<<seen[i].size();
        cout<<"; cores "<<kept<<"; after hole sieve "<<full<<"; rejected by j";
        for(auto [j,k]:holemin) cout<<" "<<j<<":"<<k;
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path/'scan.cpp').write_text(src)
    cc = shutil.which('g++') or shutil.which('clang++')
    assert cc, "C++ compiler unavailable"
    subprocess.run([cc,'-O3','-std=c++17',str(path/'scan.cpp'),'-o',str(path/'scan')],check=True)
    p = subprocess.run([str(path/'scan')],capture_output=True,check=True,timeout=265)
lines = p.stdout.decode().splitlines()
rows = [list(map(int,l.split()[1:])) for l in lines if l.startswith('C ')]
print('\n'.join(l for l in lines if not l.startswith('C ')))
# Only the non-simplex points are needed to reproduce a representative.
from struct import pack
blob = b''.join(bytes([r[0]]) + b''.join(pack('<H',x) for x in r[r[0]+2:]) for r in rows)
z = zlib.compress(blob,9)
print("remaining",len(rows),"packed bytes",len(z),"raw sha256",hashlib.sha256(blob).hexdigest())
if len(z) <= 18000:
    print("core_data",base64.b85encode(z).decode())
else:
    print("first representatives",rows[:5])
```
