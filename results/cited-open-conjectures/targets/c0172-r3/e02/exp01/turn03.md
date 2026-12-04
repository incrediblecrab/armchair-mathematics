```python
from pathlib import Path
from tempfile import mkdtemp
import hashlib, shutil, subprocess

old = Path("/tmp/marked-triangulations-k19boxdb/enumerate.cpp")
if not old.is_file():
    print("Previous generator source was not retained across runs.")
else:
    raw = old.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "97d1c09b1555cb33dd2d46e002f7ffa2b3506cd94b5fe06f235057ed966f9ea8"
    s = raw.decode().split("int main(int argc,char** argv)")[0]
    s = "#include <vector>\n" + s
    def change(a,b):
        global s
        assert s.count(a) == 1, a
        s = s.replace(a,b)
    change("int n,Orbits& orb){\n    int freq", "int n,Orbits& orb,bool* canonical_move=nullptr){\n    int freq")
    change("    int top=-1;", r'''
    // Pick a canonical inverse expansion in the child. First delete the
    // earliest minimum-degree vertex under a minimizing labeling. Then fill
    // its hole by fanning from the earliest legal apex under that labeling.
    int mind=3,legal=0,undo=0;
    while(!freq[mind])++mind;
    if(canonical_move){
        *canonical_move=false;
        int x=n-1,d=G.d[x];
        assert(d==mind && d>=3 && d<=5);
        for(int i=0;i<d;++i){
            int a=G.r[x][i];bool ok=true;
            for(int t=2;t<=d-2;++t){
                int b=G.r[x][(i+t)%d];
                ok&=find(G.r[a],G.r[a]+G.d[a],b)==G.r[a]+G.d[a];
            }
            if(ok)legal|=bit(a);
        }
        // expand() stores its fan apex first around the new vertex. At
        // degree four either end of the inserted diagonal is equivalent.
        undo=d==3?legal:bit(G.r[x][0]);
        if(d==4)undo|=bit(G.r[x][2]);
        assert(legal && (legal&undo)==undo);
    }
    int top=-1;''')
    change("        if(cmp<0){", r'''
        if(canonical_move && cmp<=0){
            if(cmp<0)*canonical_move=false;
            if(!*canonical_move){
                int j=0;while(G.d[ord[j]]!=mind)++j;
                if(ord[j]==n-1){
                    j=0;while(!(legal&bit(ord[j])))++j;
                    *canonical_move=bool(undo&bit(ord[j]));
                }
            }
        }
        if(cmp<0){''')
    s += r'''
const int base=11;
long long layers[V+1]{};
int limit;
void descend(const Rotation& G,int n){
    // All accepted presentations of one child now come from the same
    // abstract parent. Only siblings need a duplicate table.
    unordered_set<string> siblings;
    expand(G,n,[&](const Rotation& T){
        Orbits o;bool good;
        auto code=canonical(T,n+1,o,&good);
        if(!good||!siblings.insert(move(code)).second)return;
        ++layers[n+1];
        if(n+1==limit)test(T,n+1,o);
        else descend(T,n+1);
    });
}
int main(int argc,char** argv){
    assert(argc==4);
    limit=stoi(argv[1]);int blocks=stoi(argv[2]),block=stoi(argv[3]);
    assert(limit>base&&limit<=V&&block>=0&&block<blocks);
    auto start=Clock::now();
    for(int s=0;s<16;++s){
        allowed_last[s]=15;
        for(int p:pairmask)if(!(s&p))allowed_last[s]&=p;
    }
    Rotation K;
    int rows[4][3]={{1,2,3},{2,0,3},{0,1,3},{0,2,1}};
    for(int v=0;v<4;++v){K.d[v]=3;copy(rows[v],rows[v]+3,K.r[v]);}
    Orbits o;unordered_set<string> layer{canonical(K,4,o)};
    for(int n=4;n<base;++n){
        unordered_set<string> next;
        for(auto& k:layer)expand(decode(k,n),n,[&](const Rotation& T){
            next.insert(canonical(T,n+1,o));
        });
        assert((int)next.size()==expected[n+1]);layer.swap(next);
    }
    vector<string> seeds(layer.begin(),layer.end());sort(seeds.begin(),seeds.end());
    for(int i=block;i<(int)seeds.size();i+=blocks){
        ++layers[base];descend(decode(seeds[i],base),base);
    }
    if(blocks==1){
        const long long counts[]={1249,7595,49566,339722,2406841,17490241,129664753};
        for(int n=base;n<=limit;++n)assert(layers[n]==counts[n-base]);
    }
    cout<<"COMPLETE sphere "<<limit<<" residue "<<block<<"/"<<blocks<<" sphere_counts_from_11";
    for(int n=base;n<=limit;++n)cout<<" "<<layers[n];
    cout<<" orbit_disks "<<total<<" searched "<<ncalls<<" reused_checked "<<reused
        <<" boundary_counts_from_3";
    for(int i=3;i<limit;++i)cout<<" "<<hist[i];
    cout<<" elapsed "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
'''
    work = Path(mkdtemp(prefix="canonical-disk-tree-"))
    src, exe = work/"tree.cpp", work/"tree"
    src.write_text(s)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    print("Tree generator:", src, hashlib.sha256(src.read_bytes()).hexdigest(),
          "executable:", hashlib.sha256(exe.read_bytes()).hexdigest(), flush=True)
    for n in (14,15):
        p = subprocess.run([str(exe), str(n), "1", "0"], capture_output=True, text=True, timeout=250)
        print(p.stdout, p.stderr, flush=True)
        if p.returncode==3:
            (work/"rejection.txt").write_text(p.stdout)
            break
        p.check_returncode()
```
