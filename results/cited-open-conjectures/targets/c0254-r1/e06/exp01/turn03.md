```python
from pathlib import Path
import subprocess

work = Path("/tmp/order19-arms-mcrhjud6")
assert (work / "graphs18.txt").is_file()
subprocess.run(["./gen", "19"], cwd=work, check=True)

src = r'''
#define main generator_main
#include "gen.cpp"
#undef main
#include <unordered_map>

constexpr int P=18, H=19;
struct Cert {
    bool ok=false;
    int nb[18][3]{}, extra=-1;
    U black[3]{};
};
struct Tait {
    int u[27],v[27],col[27],used[18]{},ne=0;
    void edge(int a,int b){u[ne]=a;v[ne]=b;col[ne++]=-1;}
    void assign(int i,int c){
        assert(!((used[u[i]]|used[v[i]])&bit(c)));
        col[i]=c;used[u[i]]|=bit(c);used[v[i]]|=bit(c);
    }
    bool search(U left){
        if(!left)return true;
        int j=-1,k=4; U choices=0;
        for(U t=left;t;t&=t-1){
            int i=lo(t);U q=7&~(used[u[i]]|used[v[i]]);
            if(!q)return false;
            if(pop(q)<k){j=i;k=pop(q);choices=q;if(k==1)break;}
        }
        for(U t=choices;t;t&=t-1){
            int c=lo(t);assign(j,c);
            if(search(left^bit(j)))return true;
            used[u[j]]^=bit(c);used[v[j]]^=bit(c);col[j]=-1;
        }
        return false;
    }
    Cert solve(const G& g,int a=-1,int b=-1){
        for(int i=0;i<18;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1)edge(i,lo(t));
        if(a>=0)edge(a,b);
        assert(ne==27);
        U left=bit(27)-1;int k=0;
        for(int i=0;i<27;++i)if(u[i]==0||v[i]==0){assign(i,k++);left^=bit(i);}
        assert(k==3);
        Cert s;
        if(!search(left))return s;
        s.ok=true;s.extra=(a>=0?col[26]:-1);
        for(int i=0;i<18;++i)assert(used[i]==7);
        for(int i=0;i<27;++i){
            s.nb[u[i]][col[i]]=v[i];s.nb[v[i]][col[i]]=u[i];
        }
        for(int omit=0;omit<3;++omit){
            U seen=0,m=0;
            for(int i=0;i<18;++i)if(!(seen&bit(i))){
                U f=bit(i);seen|=f;
                while(f){
                    int j=lo(f);f&=f-1;
                    for(int c=0;c<3;++c)if(c!=omit){
                        U z=bit(s.nb[j][c]);
                        if(!(seen&z)){seen|=z;f|=z;if(!(m&bit(j)))m|=z;}
                        else assert(bool(m&bit(j))!=bool(m&z));
                    }
                }
            }
            assert(pop(m)==9);s.black[omit]=m;
        }
        return s;
    }
};
bool valid(const G& g,U b){
    for(int i=0;i<19;++i){
        bool black=b&bit(i);
        if(pop(g.a[i]&(black?b:~b))+(i==P&&black)>1)return false;
    }
    return true;
}
struct Arm {
    U pairmask[20][10]{},answer=0;
    int np[20]{};
    const G& g;
    explicit Arm(const G& arm):g(arm){
        G h=g;h.n++;h.add(P,H);
        for(int i=0;i<19;++i)for(U t=h.a[i];t;t&=t-1){
            int j=lo(t);
            for(U q=t&(t-1);q;q&=q-1){
                int k=lo(q);
                for(int x:{i,j,k}){
                    assert(np[x]<10);
                    pairmask[x][np[x]++]=(bit(i)|bit(j)|bit(k))^bit(x);
                }
            }
        }
    }
    bool dfs(U b,U w,U todo,int want){
        while(todo){
            int x=lo(todo);todo&=todo-1;
            bool bx=b&bit(x);U same=bx?b:w,force=0;
            for(int j=0;j<np[x];++j){
                U q=pairmask[x][j],s=q&same;
                if(s==q)return false;
                if(s)force|=q^s;
            }
            todo|=force&~(b|w);
            if(bx)w|=force;else b|=force;
        }
        U f=(bit(20)-1)&~(w|b);
        int need=want-pop(b),avail=pop(f);
        if(need<0||need>avail)return false;
        if(!f){answer=b^bit(H);return true;}
        if(!need)return dfs(b,w|f,f,want);
        if(need==avail)return dfs(b|f,w,f,want);
        U z=f&-f;
        if(2*need>=avail)return dfs(b|z,w,z,want)||dfs(b,w|z,z,want);
        return dfs(b,w|z,z,want)||dfs(b|z,w,z,want);
    }
    bool find(bool same,int weight){
        int count=(19+weight)/2;
        U b=bit(H)|(same?bit(P):0),w=same?0:bit(P);
        bool ok=dfs(b,w,b|w,count+1);
        if(ok)assert(pop(answer)==count && bool(answer&bit(P))==same && valid(g,answer));
        return ok;
    }
};
int main(){
    unordered_map<string,Cert> simple;
    int nscol=0;
    for(const G& g:load(18)){
        Cert s=Tait().solve(g);nscol+=s.ok;
        assert(simple.emplace(g.text(),s).second);
    }
    cout<<"simple kernels: colorable "<<nscol<<", noncolorable "<<simple.size()-nscol<<endl;
    ifstream in(name(19));assert(in);
    ofstream rare("missingL.txt");assert(rare);
    long long stats[3][5]{};
    string line;
    while(in>>line){
        G g;g.n=19;
        for(size_t i=0;i<line.size();i+=2)g.add(line[i]-'A',line[i+1]-'A');
        assert(pop(g.a[P])==2);
        int u=lo(g.a[P]),v=lo(g.a[P]&(g.a[P]-1));
        G k=g;k.del(u,P);k.del(v,P);k.n=18;
        int kind=0,omit=-1;
        Cert s;
        if(k.a[u]&bit(v)){
            kind=(k.a[u]&k.a[v])?2:1;
            s=Tait().solve(k,u,v);omit=s.extra;
        }else{
            k.add(u,v);s=simple.at(k.text());
            if(s.ok)for(int c=0;c<3;++c)if(s.nb[u][c]==v)omit=c;
        }
        ++stats[kind][0];
        if(s.ok){
            assert(omit>=0);
            U m=s.black[omit];
            if(!(m&(bit(u)|bit(v))))m^=bit(18)-1;
            assert(pop(m)==9 && valid(g,m));
            ++stats[kind][1];continue;
        }
        Arm test(g);
        if(test.find(false,-1)){++stats[kind][2];continue;}
        bool op=test.find(false,1);U mo=op?test.answer:0;
        bool sm=test.find(true,-1);U ms=sm?test.answer:0;
        ++stats[kind][op&&sm?3:4];
        rare<<kind<<" "<<line<<" "<<op<<" "<<mo<<" "<<sm<<" "<<ms<<"\n";
    }
    assert(in.eof());
    cout<<"kind : total, Tait-certified L, searched L, missing L but contains R, neither"<<endl;
    for(int j=0;j<3;++j){
        assert(stats[j][0]==stats[j][1]+stats[j][2]+stats[j][3]+stats[j][4]);
        cout<<j<<" :";for(auto x:stats[j])cout<<" "<<x;cout<<endl;
    }
}
'''
(work / "classify.cpp").write_text(src)
subprocess.run(["g++", "-std=c++17", "-O3", "classify.cpp", "-o", "classify"],
               cwd=work, check=True)
subprocess.run(["./classify"], cwd=work, check=True, timeout=250)
rare = (work / "missingL.txt").read_text().splitlines()
print("missing-L records (kind, paired-letter edge list, O(+1) flag/mask, S(-1) flag/mask):",
      len(rare), *rare[:16], sep="\n")
```
