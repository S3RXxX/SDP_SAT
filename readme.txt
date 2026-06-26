Structure of the project:
the hierarchy is
project/
    /GuimeraSergi-CP_report.pdf
    /readme.txt
    /computed_results.txt
    /instances/
    /out/
    /src/
        /sdp.cpp
        /run_fetch_results.sh
        /run_checker.sh
        /run_instances.sh
        /Makefile

Execution of the project:
Compiling sdp and checker in Linux
make -C src
or If only the sdp is wanted
make sdp -C src

Executing in Linux
./src/sdp < file.inp > file.out 
for instance
./src/sdp < ./instances/sdp.$n$.inp > ./out/sdp.$n$.out 
where $n$ is the problem number ranging from 0 to 110.

Executing all (you may need to give execution permission w "chmod +x src/*.sh")
./src/run_instances.sh

Then checking if they are valid results in structural sense
./src/run_checker.sh

Finally fetching the results into a single txt file
./src/run_fetch_results.sh
