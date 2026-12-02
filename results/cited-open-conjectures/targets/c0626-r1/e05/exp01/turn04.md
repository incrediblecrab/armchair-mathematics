```python
# Rebuild the half catalogue in this run; no previous workspace is needed.
import pathlib, shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
using namespace std;
using U=uint64_t;
using D=array<U,15>;
constexpr U ALL=(U(1)<<49)-1;
U nowrap[7],gt[50],bit[49];
int inv[]={0,1,4,5,2,3,6}, neg[49],p[12],m[12],cnt[49],cap[49];
set<string> cat;
U roots=0, rootcuts=0, nodes=0, caps=0, ends=0;
int md(int a){return (a%7+7)%7;}
int det(int a,int b,int c,int d){return md(a*d-b*c);}
int pop(U a){return __builtin_popcountll(a);}
int low(U a){return __builtin_ctzll(a);}
U sh(U v,int g){
    int x=g%7,y=7*(g/7);
    U w=((v&nowrap[x])<<x)|((v&~nowrap[x])>>(7-x));
    return ((w<<y)&ALL)|(w>>(49-y));
}
void add(D &v,int g,int n,int kmax){
    for(int k=min(n,kmax);k;k--) v[k]|=sh(v[k-1],g);
}
void store(int r){
    string best(12,100);
    for(int i=0;i<r;i++) if(m[i]==m[0])
    for(int j=0;j<r;j++) if(i!=j && m[j]==m[1]){
        int a=p[i],x=p[j]%7-a%7,y=p[j]/7-a/7;
        auto d=[&](int c){return det(x,y,c%7-a%7,c/7-a/7);};
        int top=0;
        for(int k=0;k<r;k++) if(d(p[k])) top=max(top,m[k]);
        for(int z=0;z<(top?r:49);z++){
            int c=top?p[z]:z;
            if((top&&m[z]!=top)||!d(c)) continue;
            int iv=inv[d(c)]; string s;
            for(int k=0;k<r;k++){
                int X=p[k]%7-a%7,Y=p[k]/7-a/7;
                int u=det(X,Y,c%7-a%7,c/7-a/7)*iv%7;
                int v=det(x,y,X,Y)*iv%7;
                s.append(m[k],char(7*v+u));
            }
            sort(s.begin(),s.end());best=min(best,s);
            if(!top) break;
        }
    }
    cat.insert(best);
}
void halves(int n,int r,U used,bool flat,const D &old){
    if(n==12){store(r);return;}
    int last=r?m[r-1]:6;
    for(int h=min(last,12-n);h;h--){
        int lo=r==1?1:0,hi=!r?0:r==1?1:flat?7:48;
        if(r && h==last) lo=max(lo,p[r-1]+1);
        for(int g=lo;g<=hi;g++) if(!(used&bit[g])){
            D v=old;
            for(int j=1;j<=h;j++) add(v,g,n+j,6);
            if(pop(v[(n+h)/2])>24) continue;
            p[r]=g;m[r]=h;
            halves(n+h,r+1,used|bit[g],flat&&g<7,v);
        }
    }
}
bool cut(const D &v,int left){
    if(v[14]&1) return true;
    for(int t:{12,14}) for(int k=t-left;k<=t;k++) if(v[k]==ALL) return true;
    return false;
}
void finish(const D &v,int left,U allowed){
    ++nodes;
    if(!left){
        printf("SURVIVOR length=24 sites (encoding x+7y):");
        for(int g=0;g<49;g++) for(int j=0;j<cnt[g];j++) printf(" %d",g);
        printf("\nmissing 12-sums:");
        for(int g=0;g<49;g++) if(!(v[12]&bit[g])) printf(" %d",g);
        puts(""); fflush(stdout);exit(0);
    }
    int mid=(25-left)/2, total=0;
    U ok=0,q=allowed; int lim[49];
    while(q){
        int g=low(q);q&=q-1;
        if(v[13]&bit[neg[g]]) continue;
        if((v[mid]|sh(v[mid-1],g))==ALL) continue;
        if(mid!=12 && (v[12]|sh(v[11],g))==ALL) continue;
        // Selecting j more copies would force a 14-zero if -j*g is
        // already realized at length 14-j. Such a cap persists below us.
        int h=min(cap[g]-cnt[g],left);
        for(int j=2;j<=h;j++){
            int a=md(-j*(g%7))+7*md(-j*(g/7));
            if(v[14-j]&bit[a]){h=j-1;break;}
        }
        if(h){ok|=bit[g];lim[g]=h;total+=h;}
    }
    if(total<left){++caps;return;}
    while(ok && total>=left){
        int g=low(ok);ok&=ok-1;total-=lim[g];
        D e=v;
        // Select the entire extra multiplicity of g; the next site is larger.
        for(int j=1;j<=lim[g];j++){
            add(e,g,24-left+j,14);
            if(cut(e,left-j)) break;
            if(total<left-j) continue;
            cnt[g]+=j;
            finish(e,left-j,ok);
            cnt[g]-=j;
        }
    }
}
int main(){
    for(int g=0;g<49;g++){
        bit[g]=U(1)<<g;neg[g]=md(-g%7)+7*md(-(g/7));
        for(int x=0;x<7;x++) if(g%7+x<7) nowrap[x]|=bit[g];
    }
    D empty{};empty[0]=1;halves(0,0,0,true,empty);
    if(cat.size()!=3353) abort();
    auto t0=chrono::steady_clock::now();
    for(const string &s:cat){
        int h[49]={};for(unsigned char g:s) ++h[g];
        D d=empty;int n=0,r=0;U allowed=0;
        for(int g=0;g<49;g++){
            cnt[g]=max(0,2*h[g]-1);cap[g]=min(11,2*h[g]+1);
            if(cnt[g]<cap[g]) allowed|=bit[g];
            if(h[g]) ++r;
            for(int j=0;j<cnt[g];j++) add(d,g,++n,14);
        }
        if(r+n!=24 || r>9) abort();
        if(cut(d,r)) ++rootcuts; else finish(d,r,allowed);
        ++roots;
        if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>195) break;
    }
    printf("completed %llu/3353 sorted half classes; root cuts=%llu; expanded nodes=%llu; capacity cuts=%llu; survivors=0 in completed classes\n",
      (unsigned long long)roots,(unsigned long long)rootcuts,(unsigned long long)nodes,(unsigned long long)caps);
}
'''
with tempfile.TemporaryDirectory(prefix="egz7_") as folder:
    w = pathlib.Path(folder)
    (w/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"), "-O3",
                    "-std=c++17", str(w/"s.cpp"), "-o", str(w/"s")], check=True)
    subprocess.run([str(w/"s")], timeout=260, check=True)
```
