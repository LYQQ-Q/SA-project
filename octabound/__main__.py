"""Module entry point for `python3 -m octabound`."""

import sys
from .cli import main

if __name__ == "__main__":
    sys.exit(main())
