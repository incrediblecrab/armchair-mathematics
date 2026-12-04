```python
from pathlib import Path
import subprocess, shutil

w, = [p for p in Path(".").glob("cubic-census-*") if (p/"g18.bin").exists()]
print("free disk MiB", shutil.disk_usage(w).free // 2**20, flush=True)
subprocess.run(["./small", "20", "20"], cwd=w, check=True, timeout=100)

(w/"solve.hpp").write_text(r'''
#pragma once
#include "gen.hpp"
inline string graph6(const G&g){
    string s(1,char(63+g.n));int k=0,b=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){
        b=b*2+int(bool(g.a[i]&bit(j)));
        if(++k==6){s+=char(63+b);b=k=0;}
    }
    if(k)s+=char(63+(b<<(6-k)));return s;
}
inline bool valid_graph(const G&g,int n){
    if(g.n!=n)return false;
    U all=bit(n)-1;
    for(int i=0;i<n;i++){
        if(pop(g.a[i])!=3 || (g.a[i]&(bit(i)|~all)))return false;
        BITS(j,g.a[i])if(!(g.a[j]&bit(i)))return false;
    }
    U b=1,seen=1;
    while(b){b=g.nbr(b)&~seen;seen|=b;}
    return seen==all;
}
inline bool valid_col(const G&g,const int*c,int k){
    for(int i=0;i<g.n;i++)if(c[i]<0||c[i]>=k)return false;
    for(int i=0;i<g.n;i++){
        U seen=0;BITS(j,g.a[i]){if(c[i]==c[j])return false;seen|=bit(c[j]);}
        if(pop(seen)!=2)return false;
    }
    return true;
}
inline bool certified_H(const G&g,const int*p){
    static const int edge[][2]={{0,3},{0,4},{0,5},{1,3},{1,4},{1,6},
                                 {2,3},{2,5},{2,6},{5,6}};
    U used=0;for(int i=0;i<7;i++){
        if(p[i]<0||p[i]>=g.n||(used&bit(p[i])))return false;
        used|=bit(p[i]);
    }
    for(auto&e:edge)if(!(g.a[p[e[0]]]&bit(p[e[1]])))return false;
    return true;
}
inline bool find_H(const G&g,int*p){
    for(int a=0;a<g.n;a++){
        U ns=g.a[a];BITS(b,ns){
            U cc=ns&g.a[b]&~(bit(b+1)-1);
            BITS(c,cc){
                U tri=bit(a)|bit(b)|bit(c);
                int x=lo(g.a[a]&~tri),y=lo(g.a[b]&~tri),z=lo(g.a[c]&~tri);
                U ext=bit(x)|bit(y)|bit(z);
                if(pop(ext)!=3 || (g.a[x]&(bit(y)|bit(z)))!=(bit(y)|bit(z)))continue;
                U q=g.a[y]&g.a[z]&~(ext|tri);
                if(!q)continue;
                int t[]={y,z,a,x,lo(q),b,c};copy(t,t+7,p);
                if(!certified_H(g,p))abort();return true;
            }
        }
    }
    return false;
}
struct Solver{
    int n,ns[22][3],other[22][3][2],seed[3],pins=2,ans[22];
    U col[22]{};L nodes=0;
    explicit Solver(const G&g):n(g.n){
        seed[0]=0;seed[1]=lo(g.a[0]);
        for(int i=0;i<n;i++){
            int t=0;BITS(j,g.a[i]){
                ns[i][t]=j;U m=g.a[j]&~bit(i);
                other[i][t][0]=lo(m);other[i][t][1]=lo(m&(m-1));++t;
                if(pins==2&&(g.a[i]&g.a[j])){
                    seed[0]=i;seed[1]=j;seed[2]=lo(g.a[i]&g.a[j]);pins=3;
                }
            }
        }
    }
    bool rec(U left,const U*d,int used,int level){
        ++nodes;
        if(!left){for(int i=0;i<n;i++)ans[i]=lo(col[i]);return true;}
        int v=-1;
        if(level<pins)v=seed[level];
        else{
            int best=99;
            BITS(i,left){int k=pop(d[i]);if(k<best){best=k;v=i;if(k==1)break;}}
        }
        left^=bit(v);
        U choices=d[v]&(bit(used+1)-1);
        while(choices){
            U c=choices&-choices;choices^=c;col[v]=c;
            U e[22];memcpy(e,d,n*sizeof(U));bool ok=true;
            for(int t=0;t<3&&ok;t++){
                int j=ns[v][t];if(!col[j]&&!(e[j]&=~c)){ok=false;break;}
                int a=other[v][t][0],b=other[v][t][1];
                if(col[a]&&col[b]){
                    ok=(pop(c|col[a]|col[b])==2);
                }else if(col[a]||col[b]){
                    if(!col[a])swap(a,b);
                    U mask=(col[a]==c)?~c:(col[a]|c);
                    ok=bool(e[b]&=mask);
                }
            }
            if(ok&&rec(left,e,used+int(c==bit(used)),level+1))return true;
        }
        col[v]=0;return false;
    }
    bool solve(int k){
        fill(col,col+n,0u);U d[22];fill(d,d+n,bit(k)-1);
        return rec(bit(n)-1,d,0,0);
    }
};
''')
(w/"scan.cpp").write_text(r'''
#include "solve.hpp"
int main(int argc,char**argv){
    int n=atoi(argv[1]);ifstream f(argc>2?argv[2]:file(n),ios::binary);if(!f)return 3;
    auto t=chrono::steady_clock::now();G g;
    L tot=0,h=0,four=0,five=0,more=0,none=0,nodes=0,worst=0;
    while(f.read((char*)&g,sizeof(G))){
        if(!valid_graph(g,n))abort();++tot;
        int p[7];if(find_H(g,p)){++h;continue;}
        Solver s(g);bool yes=s.solve(4);nodes+=s.nodes;worst=max(worst,s.nodes);
        if(yes){if(!valid_col(g,s.ans,4))abort();++four;continue;}
        bool f5=s.solve(5);int k=f5?5:n;
        if(f5||s.solve(n)){
            if(!valid_col(g,s.ans,k))abort();
            if(f5)++five;else ++more;
            cout<<"CANDIDATE "<<graph6(g)<<" k "<<k<<" colours";
            for(int i=0;i<n;i++)cout<<" "<<s.ans[i];cout<<endl;
        }else{
            if(n>=20)cout<<"unrestricted reject without H "<<graph6(g)<<endl;
            ++none;
        }
    }
    if(!f.eof()||f.gcount()!=0)abort();
    cout<<"n "<<n<<" scanned "<<tot<<" four "<<four<<" FFqbG "<<h
        <<" five "<<five<<" larger "<<more<<" no palette, no H "<<none
        <<" four-search nodes "<<nodes<<" max "<<worst<<" seconds "
        <<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
    if(argc==2&&tot!=counts[n/2])return 4;
}
''')
subprocess.run(["g++","-O3","-march=native","-std=c++17","scan.cpp","-o","scan"],
               cwd=w,check=True)
for n in (18,20):
    subprocess.run(["./scan",str(n)],cwd=w,check=True,timeout=140)
```
