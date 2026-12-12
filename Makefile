.PHONY: test bench soundness demo all

all: test bench soundness

test:
	python3 -m unittest discover -s tests -v

bench:
	python3 -m octabound bench --verbose

soundness:
	python3 -m octabound verify-soundness --domain octagon --trials 60 --with-clang

demo:
	python3 -m octabound check benchmarks/loops_relational/06_insertion_sort.c --domain octagon --show-invariants
	python3 -m octabound check benchmarks/loops_relational/14_coupled_counter_array.c --domain zone --show-invariants
	python3 -m octabound check benchmarks/loops_relational/14_coupled_counter_array.c --domain octagon --show-invariants
	python3 -m octabound check benchmarks/buggy_oob/09_bsearch_wrong_r.c --domain octagon --show-invariants
